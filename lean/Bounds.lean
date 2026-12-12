import Packing
namespace Teams
variable {L : Family} {P : List Nat}

-- A codeword has a private 1-bit against any six other codewords combined.
-- This is the standard disjunctness property used in Boolean group testing.
theorem privateBit (v : Valid P L) {x : Nat} (hx : x ∈ P)
    (active : List Nat) (few : active.length ≤ 6)
    (others : ∀ y ∈ active, y ∈ P ∧ x ≠ y) :
    ∃ l ∈ L, x ∈ l ∧ ∀ y ∈ active, y ∉ l := by
  have bound : S active (co L x) ≤ S active (fun _ => 1) :=
    mono fun y hy => v.pairs _ hx _ (others y hy).1 (others y hy).2
  rw [scon, ← loadEq active L x] at bound
  by_cases ex : ∃ l ∈ L, x ∈ l ∧ ∀ y ∈ active, y ∉ l
  · exact ex
  have le : deg L x ≤ load active L x := by
    apply mono
    intro l hl
    by_cases h : x ∈ l
    · have hpos : 1 ≤ width active l := by
        by_cases pos : 1 ≤ width active l
        · exact pos
        exfalso
        refine ex ⟨l,hl,h,?_⟩
        intro y hy yh
        have hle : hit l y ≤ width active l := term _ hy
        simp [hit,yh] at hle
        omega
      simpa [hit,h] using hpos
    · simp [hit,h]
  rw [v.seven x hx] at le
  omega

theorem no23 (v : Valid P L) (n : P.length = 23) : False := by
  have aux (r : Nat) : 9*r ≤ r*r+20 := by
    by_cases h : r ≥ 9
    · have := Nat.mul_le_mul_right r h; omega
    · have : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 := by omega
      rcases this with h|h|h|h|h|h|h|h|h <;> subst r <;> decide
  have h := mono (xs := L) (f := fun l => 9 * width P l)
    (g := fun l => width P l * width P l + 20) (fun l _ => aux _)
  rw [smul, total v, sadd, scon, v.size, n] at h
  have b := squares v
  rw [n] at b
  omega

theorem restrict {m n : Nat} (v : Valid (List.range n) L) (le : m ≤ n) :
    Valid (List.range m) L := by
  have sub : ∀ x ∈ List.range m, x ∈ List.range n := by
    intro x h
    simp at h ⊢
    omega
  exact ⟨List.nodup_range, v.size, fun x hx => v.seven _ (sub x hx),
    fun x hx y hy => v.pairs x (sub x hx) y (sub y hy)⟩

theorem upper22 {n : Nat} (v : Valid (List.range n) L) : n ≤ 22 := by
  by_cases h : 23 ≤ n
  · exact False.elim (no23 (restrict v h) (by simp))
  · omega

-- Explicit statement of the open proof obligations. No implicit axioms.
def Excludes (profile : List Nat → Family → Prop) : Prop :=
  ∀ F, Valid (List.range 22) F → profile (List.range 22) F → False

theorem upper21_if (hc : Excludes CycleProfile) (hg : Excludes GridProfile)
    {n : Nat} (v : Valid (List.range n) L) : n ≤ 21 := by
  by_cases h : 22 ≤ n
  · have v' := restrict v h
    rcases reduction v' (by simp) with c|g
    · exact False.elim (hc _ v' c)
    · exact False.elim (hg _ v' g)
  · omega

#print axioms upper22
#print axioms privateBit
#print axioms upper21_if
end Teams
