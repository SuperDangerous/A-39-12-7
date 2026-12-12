import Std
/- Teams are numbered 0,...,n-1. Each of the 39 people is a list of the teams
   they belong to. Only membership matters. A team must have 7 people, and
   any two distinct teams must have at most one person in common. -/
namespace Teams
abbrev Line := List Nat
abbrev Family := List Line

def S {α : Type} (l : List α) (f : α → Nat) : Nat := (l.map f).sum
def hit (l : Line) (x : Nat) : Nat := if x ∈ l then 1 else 0
def width (P : List Nat) (l : Line) := S P (hit l)
def deg (L : Family) (x : Nat) := S L fun l => hit l x
def co (L : Family) (x y : Nat) := S L fun l => hit l x * hit l y
structure Valid (P : List Nat) (L : Family) : Prop where
  nd : P.Nodup
  size : L.length = 39
  seven : ∀ x ∈ P, deg L x = 7
  pairs : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → co L x y ≤ 1

variable {α β : Type}
@[simp] theorem snil (f : α → Nat) : S [] f = 0 := rfl
@[simp] theorem scons (a : α) (as : List α) (f : α → Nat) :
    S (a::as) f = f a + S as f := by simp [S]
theorem scon (xs : List α) (c : Nat) : S xs (fun _ => c) = xs.length * c := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, Nat.add_mul, Nat.add_comm]
theorem sadd (xs : List α) (f g : α → Nat) :
    S xs (fun a => f a + g a) = S xs f + S xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [scons, ih]; omega
theorem smul (xs : List α) (c : Nat) (f : α → Nat) :
    S xs (fun a => c * f a) = c * S xs f := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, Nat.mul_add]
theorem swap (xs : List α) (ys : List β) (f : α → β → Nat) :
    S xs (fun a => S ys (f a)) = S ys (fun b => S xs (fun a => f a b)) := by
  induction xs with
  | nil => simp [scon]
  | cons a xs ih => simp only [scons, ih, sadd]
theorem mono {xs : List α} {f g : α → Nat} (h : ∀ a ∈ xs, f a ≤ g a) :
    S xs f ≤ S xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    simp only [scons]
    exact Nat.add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))
theorem changeS {xs : List α} {f g : α → Nat} (h : ∀ a ∈ xs, f a = g a) :
    S xs f = S xs g :=
  Nat.le_antisymm (mono fun a ha => Nat.le_of_eq (h a ha)) (mono fun a ha => Nat.le_of_eq (h a ha).symm)
theorem term {xs : List α} (f : α → Nat) {a : α} (ha : a ∈ xs) : f a ≤ S xs f := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    simp only [scons]
    rcases List.mem_cons.mp ha with h|h
    · subst b; omega
    · have := ih h; omega
theorem existsPos {xs : List α} {f : α → Nat} (h : 0 < S xs f) : ∃ a ∈ xs, 0 < f a := by
  induction xs with
  | nil => simp at h
  | cons b xs ih =>
    by_cases hb : 0 < f b
    · exact ⟨b,by simp,hb⟩
    · simp only [scons] at h
      obtain ⟨a,ha,hh⟩ := ih (by omega)
      exact ⟨a,by simp [ha],hh⟩
theorem strictS {xs : List α} {f g : α → Nat} (h : ∀ a ∈ xs, f a ≤ g a)
    {b : α} (hb : b ∈ xs) (hlt : f b < g b) : S xs f < S xs g := by
  induction xs with
  | nil => simp at hb
  | cons a xs ih =>
    simp only [scons]
    have h' : ∀ t ∈ xs, f t ≤ g t := fun t ht => h t (by simp [ht])
    have := h a (by simp)
    rcases List.mem_cons.mp hb with rfl|hb'
    · have := mono h'; omega
    · have := ih h' hb'; omega

def cap (x y : Nat) := if x = y then 7 else 1
theorem capSum {P : List Nat} (nd : P.Nodup) {x : Nat} (hx : x ∈ P) :
    S P (cap x) = P.length + 6 := by
  induction P with
  | nil => simp at hx
  | cons a P ih =>
    obtain ⟨ha,hp⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hx with h|h
    · subst a
      have : S P (cap x) = P.length * 1 := by
        rw [← scon]
        exact changeS fun y hy => ite_eq_right (by intro e; exact ha (e ▸ hy))
      simp [this, show cap x x = 7 by simp [cap], Nat.add_comm]
    · have hh : x ≠ a := by intro e; exact ha (e ▸ h)
      simp [ih hp h, show cap x a = 1 from ite_eq_right hh]; omega
variable {P : List Nat} {L : Family}
theorem diagonal (L : Family) (x : Nat) : co L x x = deg L x := by
  apply changeS
  intro l _
  simp [hit]; split <;> simp
theorem coBound (v : Valid P L) {x : Nat} (hx : x ∈ P) :
    ∀ y ∈ P, co L x y ≤ cap x y := by
  intro y hy
  unfold cap
  split
  · subst y; rw [diagonal, v.seven x hx]; decide
  · exact v.pairs _ hx _ hy (by assumption)
def load (P : List Nat) (L : Family) (x : Nat) := S L fun l => hit l x * width P l
theorem loadEq (P : List Nat) (L : Family) (x : Nat) : load P L x = S P (co L x) := by
  unfold load width co
  simp only [← smul]
  exact swap L P (fun l y => hit l x * hit l y)
theorem pressure (v : Valid P L) {x : Nat} (hx : x ∈ P) :
    load P L x ≤ P.length + 6 := by
  rw [loadEq, ← capSum v.nd hx]
  exact mono (coBound v hx)
theorem total (v : Valid P L) : S L (width P) = P.length * 7 := by
  unfold width
  rw [swap L P hit, ← scon]
  exact changeS (fun x hx => v.seven x hx)
theorem squares (v : Valid P L) :
    S L (fun l => width P l * width P l) ≤ P.length * (P.length + 6) := by
  have he : S P (load P L) = S L (fun l => width P l * width P l) := by
    unfold load
    rw [swap P L (fun x l => hit l x * width P l)]
    apply changeS
    intro l _
    simp only [Nat.mul_comm _ (width P l), smul]
    rfl
  rw [← he, ← scon]
  exact mono fun _ hx => pressure v hx

def cost (k : Nat) := k*k + 12 - 7*k
theorem costEq (k : Nat) : cost k + 7*k = k*k + 12 := by
  have h : 7*k ≤ k*k+12 := by
    by_cases h : k ≥ 7
    · have := Nat.mul_le_mul_right k h; omega
    · have : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
      rcases this with h|h|h|h|h|h|h <;> subst k <;> decide
  unfold cost; omega
theorem budget (v : Valid P L) (n : P.length = 22) :
    S L (fun l => cost (width P l)) ≤ 6 := by
  have h := changeS (xs := L) (f := fun l => cost (width P l) + 7 * width P l)
    (g := fun l => width P l * width P l + 12) (fun l _ => costEq _)
  rw [sadd, smul, total v, sadd, scon, v.size, n] at h
  have b := squares v
  rw [n] at b
  omega

def ind (k r : Nat) := if k = r then 1 else 0
def num (P : List Nat) (L : Family) (k : Nat) := S L (fun l => ind k (width P l))
theorem small (v : Valid P L) (n : P.length = 22) {l : Line} (hl : l ∈ L) :
    width P l = 1 ∨ width P l = 2 ∨ width P l = 3 ∨
    width P l = 4 ∨ width P l = 5 ∨ width P l = 6 := by
  have h := Nat.le_trans (term _ hl) (budget v n)
  generalize width P l = r at *
  change cost r ≤ 6 at h
  have := costEq r
  by_cases h7 : 7 ≤ r
  · have := Nat.mul_le_mul_right r h7; omega
  · by_cases hz : r = 0
    · subst r; contradiction
    · omega

theorem stats (v : Valid P L) (n : P.length = 22) :
    num P L 1 + num P L 2 + num P L 3 + num P L 4 + num P L 5 + num P L 6 = 39 ∧
    num P L 1 + 2*num P L 2 + 3*num P L 3 + 4*num P L 4 + 5*num P L 5 + 6*num P L 6 = 154 ∧
    6*num P L 1 + 2*num P L 2 + 2*num P L 5 + 6*num P L 6 ≤ 6 := by
  unfold num
  simp only [← smul, ← sadd]
  constructor
  · rw [show 39 = S L (fun _ => 1) by rw [scon,v.size]]
    apply changeS
    intro l hl
    rcases small v n hl with h|h|h|h|h|h <;> rw [h] <;> decide
  constructor
  · rw [show 154 = S L (width P) by rw [total v,n]]
    apply changeS
    intro l hl
    rcases small v n hl with h|h|h|h|h|h <;> rw [h] <;> decide
  · apply Nat.le_trans _ (budget v n)
    apply mono
    intro l hl
    rcases small v n hl with h|h|h|h|h|h <;> rw [h] <;> decide

theorem witnessOfNum {k : Nat} (h : 0 < num P L k) : ∃ l ∈ L, width P l = k := by
  obtain ⟨l,hl,hh⟩ := existsPos h
  refine ⟨l,hl,?_⟩
  simp [ind] at hh
  split at hh <;> omega

def short (P : List Nat) (l : Line) := if width P l < 4 then 1 else 0
def shortCount (P : List Nat) (L : Family) (x : Nat) :=
  S L (fun l => hit l x * short P l)
theorem noShort (h : shortCount P L x = 0) {l : Line} (hl : l ∈ L) (hx : x ∈ l) :
    4 ≤ width P l := by
  have he := term (fun t => hit t x * short P t) hl
  change _ ≤ shortCount P L x at he
  simp [hit,hx,h,short] at he
  omega
theorem needsShort (v : Valid P L) (n : P.length = 22) {x : Nat} (hx : x ∈ P)
    {l : Line} (hl : l ∈ L) (hx' : x ∈ l) (big : 4 < width P l) :
    0 < shortCount P L x := by
  by_cases h : shortCount P L x = 0
  · have hlt : S L (fun t => 4 * hit t x) < load P L x := by
      apply strictS _ hl
      · simp [hit,hx',big]
      · intro t ht
        by_cases e : x ∈ t
        · simpa [hit,e] using noShort h ht e
        · simp [hit,e]
    rw [smul, show S L (fun t => hit t x) = 7 from v.seven x hx] at hlt
    have := pressure v hx; omega
  · omega


theorem twoTerms {xs : List α} (f : α → Nat) {a b : α} (ha : a ∈ xs)
    (hb : b ∈ xs) (ne : a ≠ b) : f a + f b ≤ S xs f := by
  induction xs with
  | nil => simp at ha
  | cons c xs ih =>
    rw [scons]
    rcases List.mem_cons.mp ha with h|h
    · subst c
      have := term f (List.mem_of_ne_of_mem (Ne.symm ne) hb)
      omega
    rcases List.mem_cons.mp hb with g|g
    · subst c; have := term f h; omega
    have := ih h g; omega

theorem atMostOne {xs : List Nat} (nd : xs.Nodup) {f : Nat → Nat}
    (unit : ∀ x ∈ xs, f x ≤ 1)
    (unq : ∀ x ∈ xs, ∀ y ∈ xs, 0 < f x → 0 < f y → x = y) : S xs f ≤ 1 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [scons]
    have ha : a ∈ a::xs := by simp
    have sub : ∀ z ∈ xs, z ∈ a::xs := fun z hz => by simp [hz]
    obtain ⟨na,nx⟩ := List.nodup_cons.mp nd
    by_cases h : 0 < f a
    · have h0 : S xs f = 0 := by
        by_cases h' : 0 < S xs f
        · obtain ⟨y,hy,hy'⟩ := existsPos h'
          have := unq a ha y (sub _ hy) h hy'
          exact False.elim (na (this ▸ hy))
        · omega
      have := unit a ha; omega
    · have := ih nx (fun y hy => unit y (sub _ hy))
        (fun x hx y hy => unq x (sub _ hx) y (sub _ hy))
      omega
theorem overlap (v : Valid P L) {l s : Line} (hl : l ∈ L) (hs : s ∈ L)
    (ne : l ≠ s) : S P (fun x => hit l x * hit s x) ≤ 1 := by
  apply atMostOne v.nd
  · intro x _; unfold hit; split <;> split <;> decide
  intro x hx y hy h1 h2
  by_cases h : x = y
  · exact h
  have b := v.pairs _ hx _ hy h
  have h3 := twoTerms (fun t => hit t x * hit t y) hl hs ne
  change _ ≤ co L x y at h3
  by_cases a : x ∈ l <;> by_cases c : x ∈ s <;> by_cases d : y ∈ l <;> by_cases e : y ∈ s <;>
    simp [hit,a,c,d,e] at h1 h2 h3 <;> omega


theorem shortTotal (v : Valid P L) (n : P.length = 22) :
    S L (short P) = num P L 1 + num P L 2 + num P L 3 := by
  unfold num
  rw [← sadd, ← sadd]
  apply changeS
  intro l hl
  unfold short
  rcases small v n hl with h|h|h|h|h|h <;> rw [h] <;> decide

theorem longBound (v : Valid P L) (n : P.length = 22) {l : Line} (hl : l ∈ L)
    (big : 4 < width P l) : width P l ≤ num P L 1 + num P L 2 + num P L 3 := by
  rw [← shortTotal v n]
  let F := fun (x : Nat) (s : Line) => hit l x * (hit s x * short P s)
  apply Nat.le_trans (m := S P (fun x => S L (F x)))
  · apply mono
    intro x hx
    unfold F
    rw [smul]
    by_cases h : x ∈ l
    · have h' := needsShort v n hx hl h big
      have hh : hit l x = 1 := by simp [hit,h]
      rw [hh,Nat.one_mul]
      exact h'
    · simp [hit,h]
  rw [swap P L F]
  apply mono
  intro s hs
  by_cases h : width P s < 4
  · have ne : l ≠ s := by intro e; subst s; omega
    simpa [F,short,h] using overlap v hl hs ne
  · simp [F,short,h,scon]


theorem full (v : Valid P L) (n : P.length = 22) {x y : Nat} (hx : x ∈ P)
    (hy : y ∈ P) (h : shortCount P L x = 0) : co L x y = cap x y := by
  have b : S L (fun l => 4 * hit l x) ≤ load P L x := by
    apply mono
    intro l hl
    by_cases h' : x ∈ l
    · simpa [hit,h'] using noShort h hl h'
    · simp [hit,h']
  rw [smul, show S L (fun l => hit l x) = 7 from v.seven x hx, loadEq] at b
  have hh := coBound v hx _ hy
  by_cases eq : co L x y = cap x y
  · exact eq
  have lt := strictS (coBound v hx) hy (by omega)
  rw [capSum v.nd hx] at lt
  omega

theorem singleImpossible (v : Valid P L) (n : P.length = 22)
    (one : S L (short P) = 1) (two : num P L 2 > 0) (upper : ∀ s ∈ L, width P s ≤ 4) :
    False := by
  obtain ⟨l,hl,e⟩ := witnessOfNum two
  obtain ⟨x,hx,hx'⟩ := existsPos (show 0 < width P l by omega)
  have shortL : short P l = 1 := by simp [short,e]
  have lt : load P L x < S L (fun s => 4 * hit s x) := by
    apply strictS _ hl
    · rw [e]; omega
    · intro s hs
      have := upper s hs
      unfold hit; split <;> simp [this]
  rw [smul, show S L (fun s => hit s x) = 7 from v.seven x hx, loadEq] at lt
  have eq : S P (co L x) = S P (cap x) := by
    apply changeS
    intro y hy
    by_cases same : x = y
    · subst y; simp [cap,diagonal,v.seven x hx]
    by_cases h : y ∈ l
    · have le := term (fun t => hit t x * hit t y) hl
      change _ ≤ co L x y at le
      have := coBound v hx _ hy
      rw [show hit l y = 1 by simp [hit,h],Nat.mul_one] at le
      simp [cap,same] at this ⊢
      omega
    · have zero : shortCount P L y = 0 := by
        have hlt : shortCount P L y < S L (short P) := by
          apply strictS _ hl
          · simp [hit,h,shortL]
          · intro s _; unfold hit; split <;> simp
        omega
      have hf := full v n hy hx zero
      have hc : co L x y = co L y x := changeS fun _ _ => Nat.mul_comm _ _
      rw [hc,hf]
      simp [cap,same,Ne.symm same]
  rw [eq,capSum v.nd hx] at lt
  omega

def CycleProfile (P : List Nat) (L : Family) :=
  num P L 3 = 2 ∧ num P L 4 = 37
def GridProfile (P : List Nat) (L : Family) :=
  num P L 3 = 5 ∧ num P L 4 = 31 ∧ num P L 5 = 3

theorem reduction (v : Valid P L) (n : P.length = 22) :
    CycleProfile P L ∨ GridProfile P L := by
  obtain ⟨a,b,c⟩ := stats v n
  have five : 0 < num P L 5 → 5 ≤ num P L 1 + num P L 2 + num P L 3 := by
    intro h
    obtain ⟨l,hl,e⟩ := witnessOfNum h
    exact e ▸ longBound v n hl (by omega)
  have six : 0 < num P L 6 → 6 ≤ num P L 1 + num P L 2 + num P L 3 := by
    intro h
    obtain ⟨l,hl,e⟩ := witnessOfNum h
    exact e ▸ longBound v n hl (by omega)
  unfold CycleProfile GridProfile
  by_cases h : 0 < num P L 2
  · exfalso
    apply singleImpossible v n _ h
    · intro s hs
      by_cases big : 4 < width P s
      · have := longBound v n hs big; omega
      · omega
    · rw [shortTotal v n]; omega
  · omega

#print axioms reduction

end Teams
