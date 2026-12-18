import Target
import Std

/-! Common model of the ternary cube. A list counts occurrences, not distinct boxes. -/
namespace Ternary

/-- A length-indexed word, head first. -/
def Word (α : Type) : Nat → Type
  | 0 => Unit
  | n+1 => α × Word α n

/-- All six nonempty proper subsets of the three-element alphabet. -/
inductive Side where
  | one (v : Fin 3)
  | omitOne (v : Fin 3)
  deriving DecidableEq, Repr

abbrev Point := Word (Fin 3)
abbrev Box := Word Side

def Side.hit (s : Side) (x : Fin 3) : Nat :=
  match s with
  | .one v => if x = v then 1 else 0
  | .omitOne v => if x = v then 0 else 1

def hit : {d : Nat} → Box d → Point d → Nat
  | 0, _, _ => 1
  | _+1, b, x => b.1.hit x.1 * hit b.2 x.2

def tally {d : Nat} (L : List (Box d)) (x : Point d) : Nat :=
  (L.map fun b => hit b x).sum

def Double {d : Nat} (L : List (Box d)) : Prop := ∀ x, tally L x = 2

end Ternary

/-!
# An even-window obstruction for all-pair skeletons

Each window fixes some letters and leaves the remaining axes free.
We use only windows with an even number of free axes. On such a window
the size of the intersection with an all-pair box either is 1 or is
divisible by 4. Every mask disjoint from a nonempty all-pair skeleton has a singleton side.
That side balances the two window parities.
-/

namespace Ternary.Wall

variable {d : Nat}

/-- Every side of the box contains two letters. -/
def AllPair : {d : Nat} → Box d → Prop
  | 0, _ => True
  | _+1, b => match b.1 with
    | .one _ => False
    | .omitOne _ => AllPair b.2

private theorem meet (b c : Box d) (hb : AllPair b) (hc : AllPair c) :
    ∃ x : Point d, hit b x = 1 ∧ hit c x = 1 := by
  induction d with
  | zero => exact ⟨(), rfl, rfl⟩
  | succ d ih =>
    cases eb : b.1 with
    | one v => simp [AllPair, eb] at hb
    | omitOne v =>
      cases ec : c.1 with
      | one w => simp [AllPair, ec] at hc
      | omitOne w =>
        simp only [AllPair, eb, ec] at hb hc
        obtain ⟨x, hx, hy⟩ := ih b.2 c.2 hb hc
        have h : ∃ i : Fin 3, i ≠ v ∧ i ≠ w := by
          exact (by decide : ∀ a b : Fin 3, ∃ i : Fin 3, i ≠ a ∧ i ≠ b) v w
        obtain ⟨i, hv, hw⟩ := h
        exact ⟨(i,x), by simp [hit, eb, Side.hit, hv, hx],
          by simp [hit, ec, Side.hit, hw, hy]⟩

private theorem inside (L : List (Box d)) (b : Box d) (x : Point d)
    (h : b ∈ L) : hit b x ≤ tally L x := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    change hit b x ≤ hit a x + tally L x
    rcases List.mem_cons.mp h with e|e
    · subst b; omega
    · have := ih e; omega

private theorem masks_not_pair (S C : List (Box d)) (hne : S ≠ [])
    (hs : ∀ b ∈ S, AllPair b)
    (h : ∀ x : Point d, tally S x + 2 * tally C x = 2) :
    ∀ b ∈ C, ¬ AllPair b := by
  intro b hb hp
  cases S with
  | nil => contradiction
  | cons a S =>
    have ha : a ∈ a :: S := List.mem_cons_self
    obtain ⟨x, hx, hy⟩ := meet a b (hs a ha) hp
    have h₁ := inside (a :: S) a x ha
    have h₂ := inside C b x hb
    have h₃ := h x
    omega

/-- The symbol none denotes a free axis. -/
private abbrev Window := Word (Option (Fin 3))

private def isEven : {d : Nat} → Window d → Bool
  | 0, _ => true
  | _+1, t => match t.1 with
    | none => !(isEven t.2)
    | some _ => isEven t.2

/-- Sum over the points inside a window. -/
private def weight : {d : Nat} → Window d → (Point d → Nat) → Nat
  | 0, _, f => f ()
  | d+1, t, f =>
    let g := fun y : Point d => match t.1 with
      | none => f (0,y) + f (1,y) + f (2,y)
      | some i => f (i,y)
    weight t.2 g

private theorem weight_add (t : Window d) (f g : Point d → Nat) :
    weight t (fun x => f x + g x) = weight t f + weight t g := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [weight, weight, weight, ← ih]
    apply congrArg
    funext y
    cases t.1 <;> simp only
    all_goals omega

private theorem weight_mul (t : Window d) (k : Nat) (f : Point d → Nat) :
    weight t (fun x => k * f x) = k * weight t f := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [weight, weight, ← ih]
    apply congrArg
    funext y
    cases t.1 <;> simp [Nat.mul_add]

private theorem weight_two (t : Window d) : weight t (fun _ => 2) % 4 = 2 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    cases h : t.1 with
    | some i => simpa only [weight, h] using ih t.2
    | none =>
      simp only [weight, h]
      change weight t.2 (fun _ => 3 * 2) % 4 = 2
      rw [weight_mul t.2 3 (fun _ => 2)]
      have := ih t.2
      omega

private def overlap (t : Option (Fin 3)) (s : Side) : Nat :=
  match t with
  | none => s.hit 0 + s.hit 1 + s.hit 2
  | some i => s.hit i

private def vol (t : Window d) (b : Box d) : Nat := weight t (hit b)

private theorem step (t : Window (d+1)) (b : Box (d+1)) :
    vol t b = overlap t.1 b.1 * vol t.2 b.2 := by
  unfold vol
  rw [weight, ← weight_mul]
  apply congrArg
  funext x
  cases t.1 <;> simp [hit, overlap, Nat.add_mul]

private theorem pair_residue (t : Window d) (b : Box d) (hb : AllPair b) :
    (isEven t = true → vol t b % 4 = vol t b % 2) ∧
    (isEven t = false → vol t b % 2 = 0) := by
  induction d with
  | zero => exact ⟨fun _ => rfl, by simp [isEven]⟩
  | succ d ih =>
    cases eb : b.1 with
    | one v => simp [AllPair, eb] at hb
    | omitOne v =>
      simp only [AllPair, eb] at hb
      have h := ih t.2 b.2 hb
      rw [step, eb]
      cases et : t.1 with
      | none =>
        have hp : ∀ i, overlap none (.omitOne i) = 2 := by decide
        cases q : isEven t.2 <;> simp [isEven, et, hp, q] at h ⊢
        all_goals omega
      | some i =>
        by_cases h₁ : i = v <;> simp [isEven, et, overlap, Side.hit, h₁]
        exact h

private def count (L : List (Box d)) (f : Box d → Nat) : Nat :=
  (L.map f).sum

@[simp] private theorem count_cons (b : Box d) (L : List (Box d)) (f : Box d → Nat) :
    count (b :: L) f = f b + count L f := by simp [count]

private theorem count_vol (t : Window d) (L : List (Box d)) :
    weight t (tally L) = count L (vol t) := by
  induction L with
  | nil =>
    have h : weight t (fun _ => 0) = 0 := by simpa using weight_mul t 0 (fun _ => 1)
    exact h
  | cons b L ih =>
    change weight t (fun x => hit b x + tally L x) = _
    rw [weight_add, ih, count_cons]
    rfl

private def oddHit (t : Window d) (b : Box d) : Nat := vol t b % 2

private theorem skeleton_mod (t : Window d) (he : isEven t = true) (S : List (Box d))
    (hs : ∀ b ∈ S, AllPair b) :
    count S (vol t) % 4 = count S (oddHit t) % 4 := by
  induction S with
  | nil => rfl
  | cons b S ih =>
    have h₁ := (pair_residue t b (hs b List.mem_cons_self)).1 he
    have h₂ := ih fun a ha => hs a (List.mem_cons_of_mem b ha)
    simp only [count_cons]
    change vol t b % 4 = oddHit t b at h₁
    omega

private theorem masks_mod (t : Window d) (C : List (Box d)) :
    count C (vol t) % 2 = count C (oddHit t) % 2 := by
  induction C with
  | nil => rfl
  | cons b C ih =>
    simp only [count_cons, oddHit] at ih ⊢
    omega

private theorem local_bound (t : Window d) (he : isEven t = true)
    (S C : List (Box d)) (hs : ∀ b ∈ S, AllPair b)
    (h : ∀ x : Point d, tally S x + 2 * tally C x = 2) :
    2 ≤ count S (oddHit t) + 2 * count C (oddHit t) := by
  have h₁ := skeleton_mod t he S hs
  have h₂ := masks_mod t C
  have h₃ := weight_two t
  rw [← show (fun x => tally S x + 2 * tally C x) = (fun _ => 2) from funext h,
    weight_add, weight_mul, count_vol, count_vol] at h₃
  omega

/-- Sum over windows with prescribed parity; true selects even windows. -/
private def sweep : {d : Nat} → Bool → (Window d → Nat) → Nat
  | 0, p, f => if p then f () else 0
  | d+1, p, f =>
    sweep (d := d) (!p) (fun t => f (none,t)) +
    sweep (d := d) p (fun t => f (some 0,t)) +
    sweep (d := d) p (fun t => f (some 1,t)) +
    sweep (d := d) p (fun t => f (some 2,t))

private theorem sweep_mono (p : Bool) (f g : Window d → Nat)
    (h : ∀ t, isEven t = p → f t ≤ g t) : sweep p f ≤ sweep p g := by
  induction d generalizing p with
  | zero =>
    cases p
    · exact Nat.le_refl 0
    · exact h () rfl
  | succ d ih =>
    rw [sweep, sweep]
    refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (ih _ _ _ ?_) (ih _ _ _ ?_)) (ih _ _ _ ?_)) (ih _ _ _ ?_)
    all_goals
      intro t ht
      exact h _ (by simp [isEven, ht])

private theorem sweep_add (p : Bool) (f g : Window d → Nat) :
    sweep p (fun t => f t + g t) = sweep p f + sweep p g := by
  induction d generalizing p with
  | zero => cases p <;> rfl
  | succ d ih => simp only [sweep, ih]; omega

private theorem sweep_double (p : Bool) (f : Window d → Nat) :
    sweep p (fun t => 2 * f t) = 2 * sweep p f := by
  simpa only [Nat.two_mul] using sweep_add p f f

private theorem sweep_zero (p : Bool) (n : Nat) :
    sweep (d := n) p (fun _ => 0) = 0 := by
  induction n generalizing p with
  | zero => cases p <;> rfl
  | succ n ih => simp only [sweep, ih]

/-- Twice the number of even windows is 4^d + 2^d. -/
private theorem sweep_const (n : Nat) :
    sweep (d := n) true (fun _ => 2) = 4^n + 2^n ∧
    sweep (d := n) false (fun _ => 2) + 2^n = 4^n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    simp only [sweep, Bool.not_true, Bool.not_false, Nat.pow_succ]
    omega

private def score (p : Bool) (b : Box d) : Nat :=
  sweep p (fun t => oddHit t b)

private theorem attached (v : Option (Fin 3)) (t : Window d) (b : Box (d+1)) :
    oddHit (d := d+1) (v,t) b = (overlap v b.1 * vol t b.2) % 2 := by
  unfold oddHit
  exact congrArg (fun n => n % 2) (step (d := d) (v,t) b)

private theorem score_one (p : Bool) (b : Box (d+1)) (v : Fin 3) (h : b.1 = .one v) :
    score p b = score (!p) b.2 + score p b.2 := by
  have trit : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  unfold score
  rw [sweep]
  simp only [attached]
  rcases trit with rfl|rfl|rfl <;>
    simp [oddHit, overlap, h, Side.hit, sweep_zero]

private theorem score_pair (p : Bool) (b : Box (d+1)) (v : Fin 3) (h : b.1 = .omitOne v) :
    score p b = 2 * score p b.2 := by
  have trit : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  have twice : ∀ n : Nat, (2 * n) % 2 = 0 := by intro n; omega
  unfold score
  rw [sweep]
  simp only [attached]
  rcases trit with rfl|rfl|rfl <;>
    simp [oddHit, overlap, h, Side.hit, sweep_zero, twice] <;> omega

/-- Every box has 2^d odd hits; a singleton side balances the parities. -/
private theorem score_total (b : Box d) :
    score true b + score false b = 2^d ∧
    (¬ AllPair b → score true b = score false b) := by
  induction d with
  | zero => exact ⟨rfl, by simp [AllPair]⟩
  | succ d ih =>
    have h := ih b.2
    cases e : b.1 with
    | one v =>
      simp only [score_one _ _ v e, Bool.not_true, Bool.not_false, Nat.pow_succ]
      omega
    | omitOne v =>
      simp only [score_pair _ _ v e, AllPair, e, Nat.pow_succ]
      exact ⟨by omega, fun h' => congrArg (2 * ·) (h.2 h')⟩

private theorem skeleton_bound (S : List (Box d)) :
    sweep true (fun t => count S (oddHit t)) ≤ S.length * 2^d := by
  induction S with
  | nil => exact Nat.le_of_eq (by simp [count, sweep_zero])
  | cons b S ih =>
    have hb := (score_total b).1
    unfold score at hb
    simp only [count_cons, sweep_add, List.length_cons, Nat.succ_mul]
    omega

private theorem masks_bound (C : List (Box d)) (hc : ∀ b ∈ C, ¬ AllPair b) :
    2 * sweep true (fun t => count C (oddHit t)) = C.length * 2^d := by
  induction C with
  | nil => simp [count, sweep_zero]
  | cons b C ih =>
    have h₁ := (score_total b).1
    have h₂ := (score_total b).2 (hc b List.mem_cons_self)
    have h₃ := ih fun a ha => hc a (List.mem_cons_of_mem b ha)
    unfold score at h₁ h₂
    simp only [count_cons, sweep_add, List.length_cons, Nat.succ_mul]
    omega

/-- White's skeleton barrier. The two lists represent occurrences;
    neither uniqueness of words nor optimality of the masks is assumed. -/
theorem barrier (S C : List (Box d)) (hne : S ≠ [])
    (hs : ∀ b ∈ S, AllPair b)
    (h : ∀ x : Point d, tally S x + 2 * tally C x = 2) :
    2^d + 1 ≤ S.length + C.length := by
  have h₁ := skeleton_bound S
  have h₂ := masks_bound C (masks_not_pair S C hne hs h)
  have h₃ := sweep_mono (d := d) true (fun _ => 2)
    (fun t => count S (oddHit t) + 2 * count C (oddHit t))
    (fun t he => local_bound t he S C hs h)
  rw [(sweep_const d).1, sweep_add, sweep_double, h₂] at h₃
  have pos : 0 < 2^d := Nat.pow_pos (by decide)
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.add_mul, Nat.one_mul, ← Nat.mul_pow, Nat.add_mul]
  change 4^d + 2^d ≤ _
  omega

end Ternary.Wall

/-! Entry point for the Lean4Human proposition. Convert finite sets of functions
    to lists of ternary boxes without changing any membership counts. -/
namespace Ternary.Bridge

variable {j : Nat}

private def pack : {n : Nat} → (Fin n → Side) → Box n
  | 0, _ => ()
  | _+1, b => (b 0, pack (fun i => b i.succ))

private def readPoint : {n : Nat} → Point n → Fin n → Fin 3
  | 0, _ => Fin.elim0
  | _+1, x => Fin.cases (motive := fun _ => Fin 3) x.1 (readPoint x.2)

private theorem pack_pair (v : Fin j → Fin 3) :
    Wall.AllPair (pack (fun i => Side.omitOne (v i))) := by
  induction j with
  | zero => exact True.intro
  | succ n ih => exact ih (fun i => v i.succ)

private theorem pack_hit (b : Fin j → Side) (x : Point j)
    (P : Fin j → Prop) [DecidablePred P]
    (h : ∀ i, (b i).hit (readPoint x i) = if P i then 1 else 0) :
    hit (pack b) x = if ∀ i, P i then 1 else 0 := by
  induction j with
  | zero => simp [hit]
  | succ n ih =>
    have hz := h 0
    simp only [readPoint, Fin.cases_zero] at hz
    have hs := ih (fun i => b i.succ) x.2 (fun i => P i.succ)
      (fun i => by simpa only [readPoint, Fin.cases_succ] using h i.succ)
    change (b 0).hit x.1 * hit (pack (fun i : Fin n => b i.succ)) x.2 = _
    rw [hz, hs]
    by_cases e : P 0 <;> simp [e, Fin.forall_fin_succ]

private def allowed (s : Finset (Fin 3)) : Prop := s.card = 1 ∨ s.card = 2

private theorem represent (s : Finset (Fin 3)) (hs : allowed s) :
    ∃ a : Side, ∀ v, a.hit v = if v ∈ s then 1 else 0 := by
  rcases hs with h|h
  · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h
    exact ⟨.one u, fun v => by simp [hu, Side.hit]⟩
  · obtain ⟨u,v,huv,e⟩ := Finset.card_eq_two.mp h
    obtain ⟨w, hw⟩ := (by decide : ∀ a b : Fin 3, a ≠ b →
      ∃ c : Fin 3, ∀ z : Fin 3, z ≠ c ↔ z = a ∨ z = b) u v huv
    refine ⟨.omitOne w, ?_⟩
    intro z
    simp only [Side.hit, e, Finset.mem_insert, Finset.mem_singleton, ← hw z]
    by_cases hz : z = w <;> simp [hz]

private noncomputable def encode (s : Finset (Fin 3)) : Side := by
  classical
  exact if h : allowed s then (represent s h).choose else Side.one 0

private theorem encode_hit (s : Finset (Fin 3)) (hs : allowed s) (v : Fin 3) :
    (encode s).hit v = if v ∈ s then 1 else 0 := by
  rw [encode, dite_eq_left hs]
  exact (represent s hs).choose_spec v

private theorem list_count {α : Type} (l : List α) (b : α → Box j) (x : Point j)
    (P : α → Prop) [DecidablePred P]
    (h : ∀ a ∈ l, hit (b a) x = if P a then 1 else 0) :
    tally (l.map b) x = (l.filter (fun a => decide (P a))).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h₀ := h a List.mem_cons_self
    have ht := ih (fun v hv => h v (List.mem_cons_of_mem a hv))
    change hit (b a) x + tally (l.map b) x = _
    rw [h₀, ht, List.filter_cons]
    by_cases ha : P a <;> simp [ha, Nat.add_comm]

private theorem box_count {α : Type} (s : Finset α) (b : α → Box j) (x : Point j)
    (P : α → Prop) [DecidablePred P]
    (h : ∀ a ∈ s, hit (b a) x = if P a then 1 else 0) :
    tally (s.toList.map b) x = (s.filter P).card := by
  rw [list_count s.toList b x P (fun a ha => h a (Finset.mem_toList.mp ha))]
  rw [← Multiset.coe_card, Finset.card_def, Finset.filter_val,
    ← Finset.coe_toList s, Multiset.filter_coe]

theorem disproof : ¬ wishpool_target_prop := by
  rintro ⟨d, words, masks, h⟩
  dsimp only at h
  obtain ⟨hw, hm, hc, he⟩ := h
  let F := fun t : Fin d → Fin 3 => pack (fun i => Side.omitOne (t i))
  let G := fun m : Fin d → Finset (Fin 3) => pack (fun i => encode (m i))
  have hpos := Finset.card_pos.mpr hw
  have hne : words.toList.map F ≠ [] := by
    intro e
    have := congrArg List.length e
    simp only [List.length_map, Finset.length_toList, List.length_nil] at this
    omega
  have ha : ∀ b ∈ words.toList.map F, Wall.AllPair b := by
    intro b hb
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb
    exact pack_pair v
  have pointwise (x : Point d) :
      tally (words.toList.map F) x + 2 * tally (masks.toList.map G) x = 2 := by
    have h₁ := box_count words F x (fun t => ∀ i, readPoint x i ≠ t i) (by
      intro t _
      apply pack_hit _ _ (fun i => readPoint x i ≠ t i)
      intro i
      simp [Side.hit])
    have h₂ := box_count masks G x (fun m => ∀ i, readPoint x i ∈ m i) (by
      intro m hmem
      apply pack_hit _ _ (fun i => readPoint x i ∈ m i)
      intro i
      exact encode_hit (m i) (hm m hmem i) _)
    rw [h₁,h₂]
    rcases hc (readPoint x) with ⟨e,f⟩|⟨e,f⟩ <;> rw [e,f]
  have bound := Wall.barrier _ _ hne ha pointwise
  simp only [List.length_map, Finset.length_toList] at bound
  omega

end Ternary.Bridge

theorem wishpool_disproof : ¬ wishpool_target_prop := Ternary.Bridge.disproof
