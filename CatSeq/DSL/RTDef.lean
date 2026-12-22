import CatSeq.DSL.Callable
import Lean.Parser.Command

namespace CatSeq
open Lean Lean.Parser.Command

/-- Runtime binders are ordinary lexical lets. Leave the body entirely to
Lean, including nested functions, shadowing and field resolution. -/
syntax "rtdef " ident optDeclSig " := " "fun" "(" (ident " : " term),* ")" " => " "do " doSeq : command

syntax "rtdef " ident optDeclSig " := " "do " doSeq : command

macro_rules
  | `(rtdef $id:ident $sig:optDeclSig := do $body:doSeq) =>
    `(def $id $sig:optDeclSig := Source.define $(quote id.getId.toString) [] (do $body))
  | `(rtdef $id:ident $sig:optDeclSig := fun ($[$xs:ident : $ts:term],*) => do $body:doSeq) => do
    if xs.size > 8 then Macro.throwErrorAt xs[8]! "at most eight realtime arguments"
    let mut params := #[]
    let mut action ← `(do $body)
    for (x,t) in xs.zip ts do
      params := params.push (← `(($(quote x.getId.toString), $t)))
    for i in (List.range xs.size).reverse do
      let idx := Syntax.mkNumLit (toString i)
      let x : Ident := ⟨xs[i]!⟩
      action ← `(let $x:ident : Source.Expr (Source.arguments [$params,*]) $(ts[i]!) :=
                     .ref ⟨⟨$idx,by decide⟩,rfl⟩
                 $action)
    `(def $id $sig:optDeclSig :=
        Source.define $(quote id.getId.toString) [$params,*] $action)

end CatSeq
