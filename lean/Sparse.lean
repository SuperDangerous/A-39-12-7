import Packing
/- A sparse binary identifier of length 39 has a 1 at each position
   containing its label. The distance test is wt(x)+wt(y)-2*overlap >= 12.
   Unlike Valid, Sparse imposes only an upper limit of seven 1s. -/
namespace Teams
abbrev labels := List.range 22
structure Sparse (L : Family) : Prop where
  size : L.length = 39
  bound : ∀ x ∈ labels, deg L x ≤ 7
  distance : ∀ x ∈ labels, ∀ y ∈ labels, x ≠ y →
    12 + 2 * co L x y ≤ deg L x + deg L y

variable {L : Family}
theorem atLeast (v : Sparse L) {x : Nat} (hx : x ∈ labels) : 5 ≤ deg L x := by
  by_cases h : x = 0
  · have hy : 1 ∈ labels := by decide
    have := v.distance x hx 1 hy (by omega)
    have := v.bound 1 hy
    omega
  · have hy : 0 ∈ labels := by decide
    have := v.distance x hx 0 hy h
    have := v.bound 0 hy
    omega

theorem sparseBound (v : Sparse L) {x : Nat} (hx : x ∈ labels) :
    ∀ y ∈ labels, co L x y ≤ cap x y := by
  intro y hy
  unfold cap
  split
  · subst y; rw [diagonal]; exact v.bound x hx
  · have := v.distance x hx y hy (by assumption)
    have := v.bound x hx
    have := v.bound y hy
    omega

theorem singleton (v : Sparse L) {x : Nat} (hx : x ∈ labels) (few : deg L x < 7)
    {l : Line} (hl : l ∈ L) (present : x ∈ l) : width labels l ≤ 1 := by
  have unique : ∀ y ∈ labels, 0 < hit l y → x = y := by
    intro y hy h
    by_cases e : x = y
    · exact e
    have h1 := v.distance x hx y hy e
    have h2 := v.bound y hy
    have h3 := term (fun t => hit t x * hit t y) hl
    change _ ≤ co L x y at h3
    rw [show hit l x = 1 by simp [hit,present], Nat.one_mul] at h3
    omega
  apply atMostOne List.nodup_range
  · intro y _; unfold hit; split <;> decide
  · intro y hy z hz a b
    exact (unique y hy a).symm.trans (unique z hz b)

def rate (L : Family) (x : Nat) := if deg L x < 7 then 13 else 7
theorem colCharge (v : Sparse L) {l : Line} (hl : l ∈ L) :
    S labels (fun x => rate L x * hit l x) ≤ width labels l * width labels l + 12 := by
  by_cases h : width labels l ≤ 1
  · have le : S labels (fun x => rate L x * hit l x) ≤
        S labels (fun x => 13 * hit l x) := by
      apply mono
      intro x _
      apply Nat.mul_le_mul_right
      unfold rate; split <;> decide
    rw [smul] at le
    change _ ≤ 13 * width labels l at le
    by_cases e : width labels l = 0
    · omega
    · have eq : width labels l = 1 := by omega
      rw [eq] at le ⊢
      omega
  · have eq : S labels (fun x => rate L x * hit l x) =
        S labels (fun x => 7 * hit l x) := by
      apply changeS
      intro x hx
      by_cases a : x ∈ l
      · have : ¬ deg L x < 7 := fun few => h (singleton v hx few hl a)
        simp [rate,this]
      · simp [hit,a]
    rw [eq, smul]
    change 7 * width labels l ≤ _
    have := costEq (width labels l)
    omega

theorem charge (v : Sparse L) : S labels (fun x => rate L x * deg L x) ≤ 1084 := by
  have le : S L (fun l => S labels (fun x => rate L x * hit l x)) ≤
      S L (fun l => width labels l * width labels l + 12) := mono fun _ hl => colCharge v hl
  have pressure' : S labels (load labels L) ≤ S labels (fun _ => 28) := by
    apply mono
    intro x hx
    rw [loadEq]
    apply Nat.le_trans (mono (sparseBound v hx))
    rw [capSum List.nodup_range hx]
    decide
  have he : S labels (load labels L) = S L (fun l => width labels l * width labels l) := by
    unfold load
    rw [swap labels L (fun x l => hit l x * width labels l)]
    apply changeS
    intro l _
    simp only [Nat.mul_comm _ (width labels l), smul]
    rfl
  rw [he,scon,show labels.length = 22 by rfl] at pressure'
  rw [swap L labels (fun l x => rate L x * hit l x), sadd, scon, v.size] at le
  simp only [smul] at le
  unfold deg
  omega

theorem forcedSeven (v : Sparse L) : Valid labels L := by
  refine ⟨List.nodup_range,v.size,?_,?_⟩
  · intro x hx
    have := v.bound x hx
    by_cases few : deg L x < 7
    · have le : S labels (fun y => if x = y then 65 else 49) ≤
          S labels (fun y => rate L y * deg L y) := by
        apply mono
        intro y hy
        have := atLeast v hy
        unfold rate; split <;> split <;> (try subst y) <;> omega
      have eq : S labels (fun y => if x = y then 65 else 49) =
          S labels (fun y => 49 + (if x = y then 16 else 0)) := by
        apply changeS
        intro y _
        split <;> decide
      have sl := term (fun y => if x = y then 16 else 0) hx
      simp only [↓reduceIte] at sl
      rw [eq,sadd,scon,show labels.length = 22 by rfl] at le
      have := charge v
      omega
    · omega
  · intro x hx y hy h
    simpa [cap,h] using sparseBound v hx y hy

theorem sparseReduction (v : Sparse L) : CycleProfile labels L ∨ GridProfile labels L :=
  reduction (forcedSeven v) rfl
#print axioms forcedSeven
#print axioms sparseReduction
end Teams
