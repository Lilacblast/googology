import Converter

open Projection.Binding Projection.Binding.Parameters

-- The two columns on each line are the raw matrix and the constructor
-- stream obtained from the text. Only the former enters the translator.
private def code (s : String) : Option Code := do
  if s.isEmpty then return []
  (s.splitOn " ").mapM fun row => do
    let [a,b,c] := row.splitOn "," | none
    return [← a.toNat?, ← b.toNat?, (← c.toNat?) + 1]

private def output (v : Projection.Binding.Parameters.Sum) : String :=
  String.intercalate " " ((spell v).map fun
    | .stop => "-"
    | .start k => String.intercalate "," (k.map toString))

def main : IO Unit := do
  let input ← IO.getStdin
  let mut n := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let [matrixText,actual] := line.trimAsciiEnd.toString.splitOn "\t" |
      throw (IO.userError s!"Bad input at line {n+1}")
    let some matrix := code matrixText | throw (IO.userError s!"Bad columns {matrixText}")
    let some value := translate matrix | throw (IO.userError s!"Cannot decode {matrixText}")
    let expected := output value
    if actual != expected then
      throw (IO.userError s!"Matrix {matrixText}\nLean {expected}\nJS   {actual}")
    n := n+1
  IO.println s!"Lean matched {n} printed parameter trees."
