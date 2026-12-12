import Exact
open Exact
namespace Cycle

-- The 231 unordered pairs of 22 vertices are bits in one integer.
def edge (i j : Nat) : Nat := 1 <<< (max i j * (max i j - 1) / 2 + min i j)
def block (a b c d : Nat) :=
  edge a b ||| edge a c ||| edge a d ||| edge b c ||| edge b d ||| edge c d

-- Every choice of three ordinary vertices and one special vertex, ordered
-- by the two vertices outside the pivot. No graph-specific pruning.
def table : Table := Id.run do
  let mut t := #[]
  for y in [:22] do
    for x in [:y] do
      let mut choices := []
      if x < 16 then
        if y < 16 then
          for z in [16:22] do
            for w in [:16] do
              if x != w && y != w then choices := block x y z w :: choices
        else
          for z in [:16] do
            for w in [z+1:16] do
              if z != x && w != x then choices := block x y z w :: choices
      t := t.push choices.reverse
  return t

def read (data : ByteArray) (i : Nat) : Nat := data[i]!.toNat

def start (data : ByteArray) (p : Nat) : Nat := Id.run do
  let mut r := 0
  for x in [:16] do
    for y in [x+1:16] do
      if read data (p+x) &&& read data (p+y) == 0 then r := r ||| edge x y
    for y in [16:22] do r := r ||| edge x y
  return r

-- For each 2-special block, delete its ordinary pair and four cross pairs.
def root (data : ByteArray) (p base : Nat) : Nat := Id.run do
  let mut r := base
  for i in [:6] do
    let pair := read data (p+2*i) + 256 * read data (p+2*i+1)
    let mut x := 16
    let mut y := 16
    for j in [:16] do
      if pair.testBit j then
        y := x
        x := j
    if y == 16 || pair != ((1 <<< x) ||| (1 <<< y)) then return 0
    let a := 16+i
    let b := 16+(i+1)%6
    let remove := edge x y ||| edge x a ||| edge x b ||| edge y a ||| edge y b
    if r &&& remove != remove then return 0
    r := r ^^^ remove
  return r

theorem certificate {data : ByteArray} {p base : Nat}
    (h : check table data 25 (root data p base) (p+12) ≠ 0) :
    ¬ Cover table (root data p base) := sound _ _ _ _ _ h
#print axioms certificate

-- Separate finite control for table construction. Build the edge map by
-- direct position, enumerate all 3360 blocks and look up all six projections.
def testTable : IO Unit := do
  let mut i := 0
  for y in [:22] do
    for x in [:y] do
      if edge x y != 1 <<< i || edge y x != 1 <<< i then throw (IO.userError "edge index")
      i := i+1
  let mut n := 0
  for a in [:16] do
    for b in [a+1:16] do
      for c in [b+1:16] do
        for d in [16:22] do
          let bmask := block a b c d
          let mut hits := 0
          for j in [:231] do
            if bmask.testBit j then
              hits := hits+1
              if !(opts table j).contains bmask then throw (IO.userError "missing block")
          if hits != 6 then throw (IO.userError "wrong block size")
          n := n+1
  if n != 3360 || (table.toList.map List.length).sum != 6*n then
    throw (IO.userError "unexpected table size")
  IO.println "Table passed: 3360 blocks, each present at all six edges."

def replay (data : ByteArray) : IO Unit := do
  testTable
  let mut p := 0
  let mut base := 0
  let mut types := 0
  let mut roots := 0
  let mut nodes := 0
  while p < data.size do
    match read data p with
    | 255 =>
      if p+17 > data.size then throw (IO.userError "incomplete representative")
      base := start data (p+1)
      p := p+17
      types := types+1
    | 254 =>
      if p+13 ≥ data.size then throw (IO.userError "incomplete root")
      let r := root data (p+1) base
      let q := check table data 25 r (p+13)
      if q == 0 then throw (IO.userError s!"refutation failed at root {roots}, byte {p}")
      nodes := nodes + (q - (p+13))
      p := q
      roots := roots+1
      if roots % 100000 == 0 then IO.println s!"{roots} roots checked"
    | 253 =>
      if p+1 != data.size || roots != 805348 || types != 1134 then
        throw (IO.userError "invalid trailer or instance count")
      IO.println s!"Lean replay passed: {types} types, {roots} roots, {nodes} pivots."
      return
    | _ => throw (IO.userError s!"bad record at {p}")
  throw (IO.userError "missing trailer")
end Cycle

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a binary certificate")
  Cycle.replay (← IO.FS.readBinFile path)
