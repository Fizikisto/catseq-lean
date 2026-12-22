"""Offline regression tests. Never enter the live measurement function."""

from unittest import TestCase, main
from unittest.mock import Mock, patch
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np

import hw_pdm as p
from pdm_report import intervals, measure


class PdmTests(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.programs = p.fixtures()
        cls.config = p.plan(cls.programs, "taps", 2)

    def test_plan(self):
        self.assertEqual([x["tap"] for x in self.config["groups"]], [11, 10, 12, 12, 10, 11])
        for group in self.config["groups"]:
            self.assertCountEqual(group["order"], self.config["cases"])
        cases = self.config["cases"]
        for width in [1, 2, 6, 63, 64, 65]:
            for period in [105, 110]:
                for shift in [0, 1]:
                    start = 607 + shift
                    image = cases[f"w{width}-p{period}-s{shift}"]
                    self.assertEqual(image["pdm"], [
                        [0, p.OFF], [start, p.ON], [start+width, p.OFF],
                        [start+period, p.ON], [start+period+width, p.OFF], [972+shift, p.OFF]])
        template = self.programs[p.TEMPLATE]
        self.assertEqual(p.windows(template, "gates")["repeat-64"]["pdm"][2], [639, p.ON])
        self.assertTrue(p.windows(template, "paired")["strobe-64"]["strobe"])

    def test_reject_invalid_segment(self):
        segment = dict(width=1, gap=0, repeat=False, duration=5,
                       words=[0x02D30104, 0x00D00000, 0x22800000, 0x22901110, 0x22901111],
                       writes=[[3, p.ON], [4, p.OFF]])
        p.check_segment(segment)
        with self.assertRaises(ValueError):
            p.check_segment(dict(segment, words=[0x02900004] + segment["words"][1:]))
        for word in (0x22901100, 0x22901110, 0x00E00000, 0x2B9FFFFF):
            with self.assertRaises(ValueError):
                p.check_segment(dict(segment, words=segment["words"][:-1]+[word]))

    def test_paired_timer(self):
        prefix = [0x02D30104, 0x00D00000, 0x22800000, 0x22901110]
        chi, low, hold = 0x0F800000, 0x0F90000A, 0x02E30104
        segment = dict(width=12, gap=0, repeat=False, duration=16,
                       writes=[[3, p.ON], [15, p.OFF]])
        p.check_segment(dict(segment, words=prefix + [chi, low, hold, 0x22901111]))
        for body in ([low + 1, hold], [chi, low - 1, hold], [chi, 0x0F90006D, hold],
                     [chi, low], [chi, low, 0x00E00000], [chi + 1, low, hold]):
            with self.assertRaisesRegex(ValueError, "invalid paired TIM|unexpected gate"):
                p.check_segment(dict(segment, words=prefix + body + [0x22901111]))
        with self.assertRaisesRegex(ValueError, "invalid paired TIM"):
            p.check_segment(dict(segment, words=prefix + [chi]))

    def test_timeout_restores_delay_while_muted(self):
        bus = Mock()
        group = self.config["groups"][1]
        self.assertEqual(group["tap"], 10)
        bus.read.side_effect = [[p.BASE_DLY], [p.BASE_DLY], [0xA7D5C], [p.BASE_DLY]]
        with TemporaryDirectory() as out, patch.object(p, "scope") as scope:
            scope.waveform.return_value = (np.arange(4), np.zeros(4))
            scope.digital_edge.return_value = (0, 3.3)
            scope.rf_capture.side_effect = TimeoutError("trigger")
            with self.assertRaises(TimeoutError):
                p.collect(bus, Mock(), self.programs, dict(self.config, groups=[group]), Path(out))
            self.assertEqual(bus.write.call_args_list[-2].args[0], self.programs[p.CLEAN])
            self.assertEqual(bus.write.call_args_list[-1].args[0], p.delay(11)["words"])
            self.assertEqual(bus.read.call_count, 4)

    def test_interpolation(self):
        t = np.arange(7)
        self.assertEqual(intervals(t, np.array([0, 1, 1, 0, 0, 1, 0]), .5),
                         [(0.5, 2.5), (4.5, 5.5)])
        self.assertEqual(intervals(t, np.zeros(7), .5), [])

    def test_missing_first_pulse_does_not_shift_second(self):
        image = self.config["cases"]["w1-p105-s0"]
        row = dict(file="pair.npz", name="pair", rep=0, marker=0, cds_dly=p.BASE_DLY)
        t = np.arange(-400, 900) * 1e-9
        with TemporaryDirectory() as out:
            np.savez(Path(out) / row["file"], t=t, rf=np.zeros_like(t))
            envelope = ((t > 380e-9) & (t < 400e-9)).astype(float)
            with patch("pdm_report.hilbert", return_value=envelope):
                first, second = measure(Path(out), row, image, .5)
        self.assertEqual((first["start"], first["parity"], first["detected"]), (607, 0, 0))
        self.assertEqual((second["start"], second["parity"], second["detected"]), (712, 1, 1))


if __name__ == "__main__":
    main()
