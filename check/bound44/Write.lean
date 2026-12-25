import GenM
import GenA
import GenD
import GenR
import GenT

/-!
Writes one of the 62 formulas behind the bound 44 as a DIMACS file.

    write44 NAME FILE      one formula
    write44 list           the 62 names

The formulas are those of the Lean definitions in this folder. This file only gives them names and adds the header.
The parameters are the ones for which the bound 44 is derived in Lean by C. Rey González.
-/

open Sym

/-- Number of marks that come before all high points, for R_h_a_b. -/
def early (h a : Nat) : Nat := if a = 6 then max (h - 1 - a) 3 else max (h - 1 - a) 1

abbrev Writer := System.FilePath → IO (Nat × Nat)

def table : List (String × Writer) :=
  [("T24", exportCNF GenT.blocks),
   ("Y0_12", exportCNF (GenA.blocks ⟨false, 12⟩)),
   ("S20_0", exportCNF (GenM.blocks ⟨.S, 20, 0⟩)),
   ("AB19_10", exportCNF (GenF.blocks ⟨0, 0, 0, 0, 0, false, false, false, 19, 10, true, 0⟩))] ++
  ([3, 4].map fun h => (s!"V_{h}", exportCNF (GenF.blocks ⟨h, 0, 4, 0, 0, false, false, false, 23, 4, false, 0⟩))) ++
  ([(11, 12), (12, 11)].flatMap fun (a, b) => [("c", true), ("t", false)].map fun (l, c) =>
    (s!"D{l}{a}_{b}", exportCNF (GenD.blocks ⟨a, b, c⟩))) ++
  ((upto 3 12).map fun h => (s!"S23_{h}", exportCNF (GenM.blocks ⟨.S, 23, h⟩))) ++
  ((upto 3 12).map fun h => (s!"M23_{h}", exportCNF (GenM.blocks ⟨.M, 23, h⟩))) ++
  ([4, 5, 6].flatMap fun q => (upto 3 (q + 2)).map fun h =>
    (s!"KR_{h}_{q}", exportCNF (GenR.blocks ⟨h, q, 0, 0, 0, false, false, false, 23, 4, false, 0⟩))) ++
  ((upto 3 12).flatMap fun h => (upto 1 7).filterMap fun a =>
    let b := max (h - 1 - a) 1
    if h ≤ 2 * a + 1 && (a ≤ 3 || a + 2 ≤ h) then
      some (s!"R_{h}_{a}_{b}", exportCNF (GenR.blocks ⟨h, a, 0, b, 4, true, true, false, 23, 4, false, early h a⟩))
    else none)

/-- The clauses go to a second file first, because the header needs their number. -/
def write (w : Writer) (file : String) : IO Unit := do
  let body : System.FilePath := file ++ ".body"
  let (vars, clauses) ← w body
  let out ← IO.FS.Handle.mk file .write
  out.putStr s!"p cnf {vars} {clauses}\n"
  let inp ← IO.FS.Handle.mk body .read
  repeat
    let b ← inp.read 4194304
    if b.isEmpty then break
    out.write b
  IO.FS.removeFile body

def main : List String → IO UInt32
  | ["list"] => do
    for (n, _) in table do IO.println n
    return 0
  | [name, file] => do
    match table.lookup name with
    | some w => write w file; return 0
    | none => IO.eprintln s!"unknown formula {name}"; return 1
  | _ => do IO.eprintln "usage: write44 NAME FILE | write44 list"; return 2
