import Ternary.Basic

/-!
A lower bound for double covers by proper boxes.
On each product of full or singleton axes, score intersections by their
sizes modulo four. A slice detects an otherwise invisible obstruction.
-/

namespace Ternary
namespace Lower

def total {α : Type} (L : List α) (f : α → Nat) : Nat :=
  (L.map f).sum

@[simp] theorem total_nil {α : Type} (f : α → Nat) :
    total [] f = 0 := rfl

@[simp] theorem total_cons {α : Type} (b : α) (L : List α) (f : α → Nat) :
    total (b :: L) f = f b + total L f := by simp [total]

/-- Cost of an intersection of size n. -/
def cost (n : Nat) : Nat :=
  if n % 2 = 1 then 3 else if n % 4 = 2 then 2 else 0

theorem cost_subadd (m n : Nat) : cost (m + n) ≤ cost m + cost n := by
  unfold cost
  grind

theorem total_cost {α : Type} (L : List α) (f : α → Nat) :
    cost (total L f) ≤ total L (fun b => cost (f b)) := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons b L ih =>
    simp only [total_cons]
    exact Nat.le_trans (cost_subadd _ _) (Nat.add_le_add_left ih _)

/-- A sum divisible by four costing less than four consists entirely of
    multiples of four, hence every admissible slice has even total. -/
theorem even_small {α : Type} (L : List α) (f g : α → Nat)
    (hg : ∀ b, f b % 4 = 0 → g b % 2 = 0)
    (h0 : total L f % 4 = 0)
    (hsmall : total L (fun b => cost (f b)) < 4) : total L g % 2 = 0 := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    simp only [total_cons] at *
    have hb : f b % 4 = 0 := by
      have h := total_cost L f
      unfold cost at h hsmall
      grind
    have h' := ih (by omega) (by omega)
    have h'' := hg b hb
    omega

/-- Parity excludes one isolated size-two intersection. -/
theorem local_bound {α : Type} (L : List α) (f : α → Nat)
    (ht : total L f % 4 = 2)
    (hs : ∀ b, f b % 4 = 2 → ∃ g : α → Nat, g b % 2 = 1 ∧
      (∀ a, f a % 4 = 0 → g a % 2 = 0) ∧ total L g % 2 = 0) :
    6 ≤ total L (fun b => cost (f b)) := by
  induction L with
  | nil => simp at ht
  | cons b L ih =>
    simp only [total_cons] at ht hs ⊢
    by_cases h0 : f b % 4 = 0
    · have h := ih (by omega) (by
        intro a ha
        obtain ⟨g, hg, hg', he⟩ := hs a ha
        exact ⟨g, hg, hg', by have := hg' b h0; omega⟩)
      omega
    by_cases h2 : f b % 4 = 2
    · obtain ⟨g, hg, hg', he⟩ := hs b h2
      have h4 : 4 ≤ total L (fun b => cost (f b)) := by
        apply Nat.le_of_not_gt
        intro h
        have := even_small L f g hg' (by omega) h
        omega
      have : cost (f b) = 2 := by unfold cost; grind
      omega
    · have h := total_cost L f
      have h1 : cost (f b) = 3 := by unfold cost; grind
      have h2' : cost (total L f) = 3 := by unfold cost; grind
      omega


abbrev Cut := Option (Fin 3)
abbrev Window := Word Cut

/-- Number of points common to a side and one axis of a window. -/
def overlap (u : Cut) (s : Side) : Nat :=
  match u with
  | none => s.hit 0 + s.hit 1 + s.hit 2
  | some x => s.hit x

theorem overlap_cases (u : Cut) (s : Side) :
    overlap u s = 0 ∨ overlap u s = 1 ∨ overlap u s = 2 := by
  cases s with
  | one x => cases u with
      | none => revert x; decide
      | some y => revert x y; decide
  | omitOne x => cases u with
      | none => revert x; decide
      | some y => revert x y; decide

theorem overlap_slice (u : Cut) (s : Side) (h : overlap u s = 2) :
    ∃ x : Fin 3, overlap (some x) s = 1 ∧
      ∀ t : Side, overlap u t = 0 → overlap (some x) t = 0 := by
  have full : u = none := by
    cases s with
    | one x => cases u with
      | none => revert x; decide
      | some y => revert x y; decide
    | omitOne x => cases u with
      | none => revert x; decide
      | some y => revert x y; decide
  subst u
  have ex : ∃ x : Fin 3, overlap (some x) s = 1 := by
    cases s with
    | one x => revert x; decide
    | omitOne x => revert x; decide
  obtain ⟨x,hx⟩ := ex
  refine ⟨x, hx, ?_⟩
  intro t ht
  have hn : overlap none t ≠ 0 := by
    cases t with
    | one y => revert y; decide
    | omitOne y => revert y; decide
  contradiction

/-- Cardinality of the intersection of a window and a box. -/
def vol : {d : Nat} → Window d → Box d → Nat
  | 0, _, _ => 1
  | _+1, c, b => overlap c.1 b.1 * vol c.2 b.2

/-- A one-axis slice turns a residue-two intersection odd, preserving
    evenness for every intersection whose size is divisible by four. -/
theorem slice {d : Nat} (c : Window d) (b : Box d) (h : vol c b % 4 = 2) :
    ∃ c' : Window d, vol c' b % 2 = 1 ∧
      ∀ a, vol c a % 4 = 0 → vol c' a % 2 = 0 := by
  induction d with
  | zero => simp [vol] at h
  | succ d ih =>
    simp only [vol] at h
    rcases overlap_cases c.1 b.1 with hb|hb|hb
    · simp [hb] at h
    · rw [hb, Nat.one_mul] at h
      obtain ⟨c', hb', hall⟩ := ih c.2 b.2 h
      refine ⟨(c.1, c'), by simpa only [vol, hb, Nat.one_mul] using hb', ?_⟩
      intro a ha
      simp only [vol] at ha ⊢
      rcases overlap_cases c.1 a.1 with hs|hs|hs
      · simp [hs]
      · rw [hs, Nat.one_mul] at ha ⊢
        exact hall a.2 ha
      · rw [hs]; omega
    · rw [hb] at h
      obtain ⟨x, hx, hzero⟩ := overlap_slice c.1 b.1 hb
      refine ⟨(some x, c.2), ?_, ?_⟩
      · simp only [vol, hx, Nat.one_mul]; omega
      intro a ha
      simp only [vol] at ha ⊢
      rcases overlap_cases c.1 a.1 with hs|hs|hs
      · simp [hzero a.1 hs]
      · rw [hs, Nat.one_mul] at ha
        rcases overlap_cases (some x) a.1 with ht|ht|ht <;> rw [ht] <;> omega
      · rw [hs] at ha
        rcases overlap_cases (some x) a.1 with ht|ht|ht <;> rw [ht] <;> omega


/-- Sum a pointwise function over a window. -/
def mass : {d : Nat} → Window d → (Point d → Nat) → Nat
  | 0, _, f => f ()
  | d+1, c, f =>
    match c.1 with
    | none => mass (d := d) c.2 (fun x => f (0,x)) +
              mass (d := d) c.2 (fun x => f (1,x)) +
              mass (d := d) c.2 (fun x => f (2,x))
    | some i => mass (d := d) c.2 (fun x => f (i,x))

theorem mass_add {d : Nat} (c : Window d) (f g : Point d → Nat) :
    mass c (fun x => f x + g x) = mass c f + mass c g := by
  induction d with
  | zero => rfl
  | succ d ih =>
    cases h : c.1 <;> simp only [mass, h, ih] <;> omega

theorem mass_mul {d : Nat} (c : Window d) (r : Nat) (f : Point d → Nat) :
    mass c (fun x => r * f x) = r * mass c f := by
  induction d with
  | zero => rfl
  | succ d ih =>
    cases h : c.1 <;> simp only [mass, h, ih, Nat.mul_add]

theorem mass_hit {d : Nat} (c : Window d) (b : Box d) :
    mass c (hit b) = vol c b := by
  induction d with
  | zero => rfl
  | succ d ih =>
    cases h : c.1 <;> simp only [mass, h, hit, mass_mul, ih, vol, overlap, Nat.add_mul]

theorem mass_tally {d : Nat} (c : Window d) (L : List (Box d)) :
    mass c (tally L) = total L (vol c) := by
  induction L with
  | nil =>
    have h : mass c (fun _ => 0) = 0 := by
      simpa using mass_mul c 0 (fun _ => 1)
    exact h
  | cons b L ih =>
    change mass c (fun x => hit b x + tally L x) = _
    rw [mass_add, mass_hit, ih, total_cons]

theorem mass_two {d : Nat} (c : Window d) :
    mass c (fun _ => 2) % 4 = 2 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have := ih c.2
    cases h : c.1 <;> simp only [mass, h] <;> omega

theorem double_mod {d : Nat} {L : List (Box d)} (h : Double L) (c : Window d) :
    total L (vol c) % 4 = 2 := by
  rw [← mass_tally, show tally L = (fun _ => 2) from funext h]
  exact mass_two c

theorem per_window {d : Nat} {L : List (Box d)} (h : Double L) (c : Window d) :
    6 ≤ total L (fun b => cost (vol c b)) := by
  refine local_bound L (vol c) (double_mod h c) ?_
  intro b hb
  obtain ⟨c', hb', ha⟩ := slice c b hb
  have := double_mod h c'
  exact ⟨vol c', hb', ha, by omega⟩

/-- Number of two-element sides of a box. -/
def pairs : {d : Nat} → Box d → Nat
  | 0, _ => 0
  | _+1, b => match b.1 with
    | .one _ => pairs b.2
    | .omitOne _ => pairs b.2 + 1

theorem pairs_le {d : Nat} (b : Box d) : pairs b ≤ d := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    have := ih b.2
    cases h : b.1 <;> simp only [pairs, h] <;> omega

variable (P Q : Nat)

/-- Weighted sum over all windows: full axes have weight P and each
    singleton axis has weight Q. -/
def census : {d : Nat} → (Window d → Nat) → Nat
  | 0, f => f ()
  | d+1, f => census (d := d) fun c =>
      P * f (none,c) + Q * (f (some 0,c) + f (some 1,c) + f (some 2,c))

theorem census_mono {d : Nat} {f g : Window d → Nat} (h : ∀ c, f c ≤ g c) :
    census P Q f ≤ census P Q g := by
  induction d with
  | zero => exact h ()
  | succ d ih =>
    rw [census, census]
    apply ih
    exact fun _ => Nat.add_le_add (Nat.mul_le_mul_left _ (h _))
      (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add (h _) (h _)) (h _)))

theorem census_add {d : Nat} (f g : Window d → Nat) :
    census P Q (fun c => f c + g c) = census P Q f + census P Q g := by
  induction d with
  | zero => rfl
  | succ d ih =>
    conv => rhs; rw [census, census, ← ih]
    rw [census]
    apply congrArg
    funext c
    simp only [Nat.mul_add]
    omega

theorem census_mul {d : Nat} (r : Nat) (f : Window d → Nat) :
    census P Q (fun c => r * f c) = r * census P Q f := by
  induction d with
  | zero => rfl
  | succ d ih =>
    conv => rhs; rw [census, ← ih]
    rw [census]
    apply congrArg
    funext c
    grind

theorem census_const (d r : Nat) :
    census P Q (d := d) (fun _ => r) = r * (P + 3*Q)^d := by
  induction d generalizing r with
  | zero => simp [census]
  | succ d ih =>
    rw [census, ih, Nat.pow_succ]
    grind

theorem census_total {d : Nat} (L : List (Box d)) (f : Window d → Box d → Nat) :
    census P Q (fun c => total L (f c)) = total L (fun b => census P Q (fun c => f c b)) := by
  induction L with
  | nil => simp [census_const]
  | cons b L ih =>
    simp only [total_cons, census_add, ih]

theorem cost_double (n : Nat) : cost (2*n) = 2*(n % 2) := by
  unfold cost
  grind


theorem axes_one (v : Fin 3) (n : Nat) (u : Nat → Nat) (hu : u 0 = 0) :
    P * u (overlap none (.one v) * n) +
      Q * (u (overlap (some 0) (.one v) * n) +
           u (overlap (some 1) (.one v) * n) +
           u (overlap (some 2) (.one v) * n)) = (P+Q) * u n := by
  have h : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases h with rfl|rfl|rfl <;>
    simp [overlap, Side.hit, hu, Nat.add_mul]

theorem axes_pair (v : Fin 3) (n : Nat) (u : Nat → Nat) (hu : u 0 = 0) :
    P * u (overlap none (.omitOne v) * n) +
      Q * (u (overlap (some 0) (.omitOne v) * n) +
           u (overlap (some 1) (.omitOne v) * n) +
           u (overlap (some 2) (.omitOne v) * n)) = P * u (2*n) + 2*Q * u n := by
  have h : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases h with rfl|rfl|rfl <;>
    simp [overlap, Side.hit, hu] <;> grind

theorem census_one {d : Nat} (b : Box (d+1)) (v : Fin 3) (h : b.1 = .one v)
    (u : Nat → Nat) (hu : u 0 = 0) :
    census P Q (fun c => u (vol c b)) =
    (P+Q) * census P Q (fun c => u (vol c b.2)) := by
  rw [census, ← census_mul]
  apply congrArg
  funext c
  simp only [vol,h]
  exact axes_one P Q v _ u hu

theorem census_pair {d : Nat} (b : Box (d+1)) (v : Fin 3) (h : b.1 = .omitOne v)
    (u : Nat → Nat) (hu : u 0 = 0) :
    census P Q (fun c => u (vol c b)) =
    P * census P Q (fun c => u (2*vol c b.2)) + 2*Q * census P Q (fun c => u (vol c b.2)) := by
  rw [census, ← census_mul, ← census_mul, ← census_add]
  apply congrArg
  funext c
  simp only [vol,h]
  exact axes_pair P Q v _ u hu

theorem odd_box {d : Nat} (b : Box d) :
    census P Q (fun c => vol c b % 2) =
    (2*Q)^pairs b * (P+Q)^(d-pairs b) := by
  induction d with
  | zero => simp [pairs, census, vol]
  | succ d ih =>
    have hk := pairs_le b.2
    cases h : b.1 with
    | one v =>
      rw [census_one P Q b v h (fun n => n % 2) rfl, ih]
      simp only [pairs, h, show d + 1 - pairs b.2 = (d - pairs b.2) + 1 by omega,
        Nat.pow_succ]
      grind
    | omitOne v =>
      rw [census_pair P Q b v h (fun n => n % 2) rfl, ih]
      simp only [show ∀ n : Nat, 2*n % 2 = 0 by intro n; omega, census_const,
        pairs, h, Nat.pow_succ, Nat.succ_sub_succ_eq_sub]
      grind


/-- Cost of a box with k pair sides after weighting all windows. -/
def weight (d k : Nat) : Nat :=
  (3*(2*Q)^k + 2*k*P*(2*Q)^(k-1)) * (P+Q)^(d-k)

theorem weight_one (d k : Nat) (hk : k ≤ d) :
    weight P Q (d+1) k = (P+Q) * weight P Q d k := by
  unfold weight
  rw [show d + 1 - k = (d - k) + 1 by omega, Nat.pow_succ]
  grind

theorem weight_pair (d k : Nat) :
    weight P Q (d+1) (k+1) =
      P * (2 * ((2*Q)^k * (P+Q)^(d-k))) + 2*Q * weight P Q d k := by
  unfold weight
  simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.pow_succ]
  cases k with
  | zero => grind
  | succ k => simp only [Nat.add_sub_cancel, Nat.pow_succ]; grind

theorem per_box {d : Nat} (b : Box d) :
    census P Q (fun c => cost (vol c b)) = weight P Q d (pairs b) := by
  induction d with
  | zero => simp [pairs, census, vol, cost, weight]
  | succ d ih =>
    cases h : b.1 with
    | one v =>
      rw [census_one P Q b v h cost rfl, ih]
      simp only [pairs, h, weight_one P Q d _ (pairs_le b.2)]
    | omitOne v =>
      rw [census_pair P Q b v h cost rfl, ih]
      simp only [cost_double, census_mul, odd_box, pairs, h, weight_pair]

/-- Weighted lower bound with arbitrary nonnegative integer axis weights.
    P is the weight of a full axis, Q of each singleton. -/
theorem weighted {d : Nat} {L : List (Box d)} (h : Double L) :
    6*(P + 3*Q)^d ≤ (L.map fun b => weight P Q d (pairs b)).sum := by
  have hs := census_mono P Q (per_window h)
  rw [census_const, census_total P Q L (fun c b => cost (vol c b))] at hs
  simp only [per_box] at hs
  exact hs


theorem weight_uniform {d k : Nat} (hk : k ≤ d) :
    weight 1 1 d k = (3+k)*2^d := by
  have hx : 2*k*1*(2*1)^(k-1) = k * 2^k := by
    cases k with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_one]; grind
  unfold weight
  rw [hx, Nat.mul_one, show 1+1=2 by rfl,
    ← Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hk]

theorem uniform_total {d : Nat} (L : List (Box d)) :
    (L.map fun b => weight 1 1 d (pairs b)).sum =
    (L.map fun b => 3 + pairs b).sum * 2^d := by
  induction L with
  | nil => simp
  | cons b L ih =>
    simp only [List.map_cons, List.sum_cons, weight_uniform (pairs_le b), ih, Nat.add_mul]

/-- Uniform-window bound retaining the actual number of pair sides. -/
theorem score {d : Nat} {L : List (Box d)} (h : Double L) :
    6*2^d ≤ (L.map fun b => 3 + pairs b).sum := by
  have hs := weighted 1 1 h
  rw [uniform_total, show 1 + 3*1 = 2*2 from rfl, Nat.mul_pow, ← Nat.mul_assoc] at hs
  exact Nat.le_of_mul_le_mul_right hs (Nat.pow_pos (by decide))

theorem score_le {d : Nat} (L : List (Box d)) :
    (L.map fun b => 3 + pairs b).sum ≤ (d+3)*L.length := by
  induction L with
  | nil => simp
  | cons b L ih =>
    have := pairs_le b
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

end Lower

/-- Every double cover of the ternary cube by proper boxes satisfies this
    explicit lower bound on its size (counting multiplicity). -/
theorem lower_bound {d : Nat} {L : List (Box d)} (h : Double L) :
    6*2^d ≤ (d+3)*L.length :=
  Nat.le_trans (Lower.score h) (Lower.score_le L)

end Ternary
