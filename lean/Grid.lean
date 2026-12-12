import Std
namespace Grid

-- A class is a 31-bit set of line labels. Compatibility means exactly one
-- shared label (the intersection mask is a positive power of two).
def meets (a b : Nat) : Bool :=
  let v := a &&& b
  v != 0 && (v &&& (v-1)) == 0

def possible : Nat → Nat → List Nat → Bool
  | _, 0, _ => true
  | 0, _+1, _ => true -- inconclusive on fuel exhaustion
  | _+1, _+1, [] => false
  | fuel+1, k+1, a::xs =>
    if xs.length < k then false
    else possible fuel k (xs.filter (meets a)) || possible fuel (k+1) xs

theorem hasClique (fuel k : Nat) (xs ys : List Nat) (sub : ys.Sublist xs)
    (pair : ys.Pairwise (fun a b => meets a b = true)) (size : ys.length = k) :
    possible fuel k xs = true := by
  induction fuel generalizing k xs ys with
  | zero => cases k <;> rfl
  | succ fuel ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have bound := sub.length_le
      cases xs with
      | nil => simp only [List.length_nil] at bound; omega
      | cons a xs =>
        simp only [List.length_cons] at bound
        rw [possible,ite_eq_right (by omega)]
        cases sub with
        | cons _ s => exact Bool.or_eq_true_iff.mpr (Or.inr (ih _ _ _ s pair size))
        | cons_cons _ s =>
          obtain ⟨all,rest⟩ := List.pairwise_cons.mp pair
          have ss := s.filter (meets a)
          rw [List.filter_eq_self.mpr all] at ss
          exact Bool.or_eq_true_iff.mpr (Or.inl (ih _ _ _ ss rest (by simpa using size)))

theorem sound (xs : List Nat) (failed : possible xs.length 7 xs = false) :
    ¬ ∃ ys : List Nat, ys.Sublist xs ∧ ys.Pairwise (fun a b => meets a b = true) ∧ ys.length = 7 := by
  rintro ⟨ys,s,h,n⟩
  have := hasClique xs.length 7 xs ys s h n
  simp [failed] at this
#print axioms sound

-- Construct the 7-line patterns through a potential outside point.
-- Partition the 15 grid points by choosing a trace through the largest
-- still uncovered point. The optional all-outside line has label zero.
def classes (index : Array (List (Nat × Nat))) (empty : Bool) :
    Nat → Nat → Nat → List Nat
  | 0, free, labels => if free == 0 then [labels] else []
  | k+1, free, labels =>
    if free == 0 then
      if k == 0 && empty then [labels ||| 1] else []
    else
      (index[free.log2]!).flatMap fun (trace,bit) =>
        if (trace &&& free) == trace then
          classes index empty k (free ^^^ trace) (labels ||| bit)
        else []

def compatible (traces : List Nat) : Bool := Id.run do
  let mut idx := Array.replicate 15 ([] : List (Nat × Nat))
  for t in traces, i in [:traces.length] do
    for j in [:15] do
      if t.testBit j then idx := idx.set! j ((t,1 <<< i)::idx[j]!)
  let xs := classes idx (traces.head! == 0) 7 32767 0
  return possible xs.length 7 xs

-- Each A point uses either four triangles plus a singleton, or three
-- triangles plus an AB double and an AC double. Store all local choices
-- without normalising any labels of the grid.
structure Choice where
  bc : Nat
  misses : Nat
  traces : List Nat
  deriving Inhabited

def bit (x : Nat) := 1 <<< x
def localChoices (a : Nat) (bs cs : List Nat) (skip : Option Nat)
    (used : Nat) (ts : List Nat) : List Choice :=
  match bs with
  | [] => match skip,cs with
          | none,[] => [⟨used,0,bit a :: ts⟩]
          | some b,[c] => [⟨used,bit b ||| bit (5+c),
            (bit a ||| bit (5+b)) :: (bit a ||| bit (10+c)) :: ts⟩]
          | _,_ => []
  | b::tail =>
    (if skip.isNone then localChoices a tail cs (some b) used ts else []) ++
    cs.flatMap fun c =>
      if c == b then [] else
        localChoices a tail (cs.erase c) skip (used ||| bit (5*b+c))
          ((bit a ||| bit (5+b) ||| bit (10+c))::ts)

def options := (List.range 5).map fun a =>
  let ns := (List.range 5).erase a
  localChoices a ns ns none 0 []

-- At most one A singleton. match every B and C endpoint used in a
-- double with A to one remaining BC edge. The omitted B and C endpoints
-- give the remaining singleton traces when there is an A singleton.
def finish (used misses : Nat) (ts : List Nat) (single : Bool) : Nat := Id.run do
  let mut need := misses
  let mut lines := ts
  for b in [:5] do
    for c in [:5] do
      if b != c && !used.testBit (5*b+c) then
        let ends := bit b ||| bit (5+c)
        if need &&& ends != ends then return 0
        need := need ^^^ ends
        lines := (bit (5+b) ||| bit (10+c)) :: lines
  if need != 0 then return 0
  if single then
    for j in [:10] do
      if !misses.testBit j then lines := bit (5+j) :: lines
  else lines := 0 :: lines
  if lines.length != 31 || compatible lines then return 1000000000
  return 1

def enumerate (used misses : Nat) (ts : List Nat) (single : Bool) :
    List (List Choice) → Nat
  | [] => finish used misses ts single
  | head::tail => head.foldl (fun acc c =>
      if (c.misses == 0 && single) || used &&& c.bc != 0 || misses &&& c.misses != 0 then acc
      else acc + enumerate (used ||| c.bc) (misses ||| c.misses) (c.traces ++ ts)
                   (single || c.misses == 0) tail) 0
end Grid
def main : IO Unit := do
  let count := Grid.enumerate 0 0 [] false Grid.options
  IO.println s!"Grid: {count} unnormalised projections."
  if count != 76032 then throw (IO.userError "bad count or compatible family detected")
