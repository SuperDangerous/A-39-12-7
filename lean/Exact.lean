import Std
/- Proof of soundness of the binary refutation checker. A mask is a set
   of edges. A block is admissible when it occurs in the candidate list
   of every edge it contains. The producer never chooses the lists. -/
namespace Exact
abbrev Table := Array (List Nat)
def opts (t : Table) (i : Nat) : List Nat := t[i]?.getD []
def Allowed (t : Table) (b : Nat) : Prop :=
  ∀ i, b.testBit i = true → b ∈ opts t i

inductive Cover (t : Table) : Nat → Prop
  | empty : Cover t 0
  | add {b r} : Allowed t b → b &&& r = 0 → Cover t r → Cover t (b ||| r)

theorem bits {a b : Nat} (h : a &&& b = 0) (i : Nat) :
    (a.testBit i && b.testBit i) = false := by
  rw [← Nat.testBit_and, h]; simp

theorem pivot {t : Table} {r : Nat} (h : Cover t r) (i : Nat) (hi : r.testBit i = true) :
    ∃ b ∈ opts t i, b &&& r = b ∧ Cover t (r ^^^ b) := by
  induction h with
  | empty => simp at hi
  | @add a r legal dis rest ih =>
    by_cases ha : a.testBit i = true
    · refine ⟨a,legal i ha,?_,?_⟩
      · rw [Nat.and_or_distrib_left,Nat.and_self,dis,Nat.or_zero]
      · have : (a ||| r) ^^^ a = r := by
          apply Nat.eq_of_testBit_eq
          intro j
          have hd := bits dis j
          rw [Nat.testBit_xor, Nat.testBit_or]
          cases h1 : a.testBit j <;> cases h2 : r.testBit j <;> simp_all
        rw [this]; exact rest
    · obtain ⟨b,hb,sub,tail⟩ := ih (by simpa [Nat.testBit_or,ha] using hi)
      refine ⟨b,hb,?_,?_⟩
      · apply Nat.eq_of_testBit_eq
        intro j
        have hsub := congrArg (fun m : Nat => m.testBit j) sub
        simp only [Nat.testBit_and] at hsub
        rw [Nat.testBit_and,Nat.testBit_or]
        cases h1 : b.testBit j <;> cases h2 : r.testBit j <;> simp_all
      · have ds : a &&& b = 0 := by
          calc
            _ = a &&& (b &&& r) := by rw [sub]
            _ = 0 := by rw [Nat.and_comm b r, ← Nat.and_assoc,dis,Nat.zero_and]
        rw [show (a ||| r) ^^^ b = a ||| (r ^^^ b) by
              apply Nat.eq_of_testBit_eq
              intro j
              have hd := bits ds j
              simp only [Nat.testBit_xor,Nat.testBit_or]
              cases h1 : a.testBit j <;> cases h2 : b.testBit j <;>
                cases h3 : r.testBit j <;> simp_all]
        exact .add legal (by rw [Nat.and_xor_distrib_left, dis, ds, Nat.xor_self]) tail

-- Read one subtree for every feasible choice. Zero means failure.
def children (r : Nat) (recCheck : Nat → Nat → Nat) : List Nat → Nat → Nat
  | [], p => p
  | b::bs,p =>
    if b &&& r = b then
      let q := recCheck (r ^^^ b) p
      if q = 0 then 0 else children r recCheck bs q
    else children r recCheck bs p

theorem children_ok (r : Nat) (f : Nat → Nat → Nat) (bs : List Nat) (p : Nat)
    (ok : children r f bs p ≠ 0) (b : Nat) (hb : b ∈ bs) (feasible : b &&& r = b) :
    ∃ q, f (r ^^^ b) q ≠ 0 := by
  induction bs generalizing p with
  | nil => simp at hb
  | cons a bs ih =>
    rw [children] at ok
    by_cases h : a &&& r = a
    · simp only [h, ↓reduceIte] at ok
      by_cases fail : f (r ^^^ a) p = 0
      · simp [fail] at ok
      simp only [fail, ↓reduceIte] at ok
      rcases List.mem_cons.mp hb with e|e
      · subst b; exact ⟨p,fail⟩
      · exact ih _ ok e
    · simp only [h, ↓reduceIte] at ok
      exact ih p ok (List.mem_of_ne_of_mem (by intro e; subst b; contradiction) hb)

def check (t : Table) (data : ByteArray) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel+1,r,p =>
    if hp : p < data.size then
      let edge := data[p].toNat
      if r.testBit edge then children r (check t data fuel) (opts t edge) (p+1)
      else 0
    else 0

theorem sound (t : Table) (data : ByteArray) (fuel r p : Nat)
    (ok : check t data fuel r p ≠ 0) : ¬ Cover t r := by
  induction fuel generalizing r p with
  | zero => simp [check] at ok
  | succ k ih =>
    intro h
    rw [check] at ok
    by_cases hp : p < data.size
    · simp only [hp, ↓reduceDIte] at ok
      by_cases he : r.testBit data[p].toNat = true
      · simp only [he, ↓reduceIte] at ok
        obtain ⟨b,hb,sub,tail⟩ := pivot h _ he
        obtain ⟨q,hq⟩ := children_ok _ _ _ _ ok b hb sub
        exact ih _ q hq tail
      · simp [he] at ok
    · simp [hp] at ok
#print axioms sound
end Exact
