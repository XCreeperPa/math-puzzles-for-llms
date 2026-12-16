import Cert
open Cert

def parseOp (line : String) : Option Op := do
  match line.splitOn " " with
  | ["g",i,x,y] => return .g (← i.toNat?) (← x.toInt?) (← y.toInt?)
  | ["r",i] => return .r (← i.toNat?)
  | ["s",m] => return .s (← m.toNat?)
  | _ => none

def main (args : List String) : IO Unit := do
  let file := args.headD ".lake/cases.txt"
  let lines ← IO.FS.lines file
  let mut n := 2
  let mut cost := 0
  let mut total := 0
  let mut ops := #[]
  for line in lines.push "case 43 0" do
    match line.splitOn " " with
    | ["case",s,k] =>
      if n ≥ 3 then
        unless check n cost ops.toList do
          throw (IO.userError s!"n={n}, expected {cost}, replay: {repr (replay n ops.toList)}")
        IO.println s!"n={n}  moves={cost}  OK"
        total := total + cost
      unless s.toNat? == some (n+1) do throw (IO.userError "case order")
      n := n+1
      let some c := k.toNat? | throw (IO.userError "cost")
      cost := c
      ops := #[]
    | _ =>
      let some o := parseOp line | throw (IO.userError line)
      ops := ops.push o
  unless n == 43 do throw (IO.userError "incomplete")
  IO.println s!"40 cases, {total} moves"
