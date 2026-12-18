import Ternary.SupportDefs

/-!
# Pair supports of exact covers

A box has a Boolean word marking which sides are pairs. This section
justifies the entire arithmetic interface of the finite search. The
projection identities are proved before specializing the dimension.
-/
namespace Ternary.Support
open Lower Chart

variable {d : Nat}

def same : Side → Bool → Nat
  | .one _, false | .omitOne _, true => 1
  | _, _ => 0

def indicator : {d : Nat} → Box d → Word Bool d → Nat
  | 0, _, _ => 1
  | _+1, x, y => same x.1 y.1 * indicator x.2 y.2

/-- Number of occurrences with a given Boolean pair-support vector. -/
def freq (L : List (Box d)) (y : Word Bool d) := total L (fun x => indicator x y)

private theorem index_insert (x : Box (d+1)) (i : Fin (d+1)) (y : Word Bool d) (v : Bool) :
    indicator x (extendAt y i v) = same (axis x i) v * indicator (shrink x i) y := by
  induction d with
  | zero => rw [show i = 0 by omega]; rfl
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      change same x.1 y.1 * indicator x.2 (extendAt y.2 j v) =
        same (axis x.2 j) v * (same x.1 y.1 * indicator (shrink x.2 j) y.2)
      rw [ih, Nat.mul_left_comm]

private theorem one_box (s : Side) (r : Nat) :
    bound (same s false * r) (same s true * r) (s.hit 0 * r) (s.hit 1 * r) (s.hit 2 * r) := by
  have he := side_mass s
  have hs (v : Fin 3) : s.hit v * r ≤ r := by
    cases s <;> simp only [Side.hit] <;> split <;> simp
  have h₀ := hs 0
  have h₁ := hs 1
  have h₂ := hs 2
  have hv := congrArg (fun k => k*r) he
  cases s <;> simp only [same, isPair, Nat.add_mul, Nat.one_mul, Nat.zero_mul, bound] at hv ⊢ <;>
    omega

private theorem project (L : List (Box (d+1))) (i : Fin (d+1)) (y : Word Bool d) :
    bound (freq L (extendAt y i false)) (freq L (extendAt y i true))
      (freq (restrictList L i 0) y) (freq (restrictList L i 1) y)
      (freq (restrictList L i 2) y) := by
  simp only [freq, restrict_total, index_insert]
  induction L with
  | nil => simp [bound]
  | cons x xs ih =>
    have hx := one_box (axis x i) (indicator (shrink x i) y)
    simp only [total_cons, bound] at hx ih ⊢
    omega

private theorem one_even {L : List (Box 1)} (h : Double L) :
    freq L (false,()) % 2 = 0 := by
  have hc (x : Box 1) :
      2 ^ pairs x = indicator x (false,()) + 2 * indicator x (true,()) := by
    rcases x with ⟨b, u⟩
    cases b <;> simp [pairs, indicator, same]
  have hv := volume h
  simp only [hc, total_plus, total_scale] at hv
  unfold freq
  omega

private theorem parity {L : List (Box 2)} (h : Double L) (i : Fin 2)
    (z : freq L (extendAt (n := 1) (false,()) i false) = 0) :
    freq L (extendAt (n := 1) (false,()) i true) ≠ 1 := by
  have hp := project (d := 1) L i (false,())
  have h₀ := one_even (restrict_double (d := 1) h i 0)
  have h₁ := one_even (restrict_double (d := 1) h i 1)
  have h₂ := one_even (restrict_double (d := 1) h i 2)
  unfold bound at hp
  omega

private def prof2 (L : List (Box 2)) : P2 :=
  ((freq L (false, false, ()), freq L (true, false, ())),
   (freq L (false, true, ()), freq L (true, true, ())))

private theorem regroup2 (L : List (Box 2)) (g : Nat → Nat) :
    total L (fun x => g (pairs x)) =
      g 0*c20 (prof2 L) + g 1*c21 (prof2 L) + g 2*c22 (prof2 L) := by
  have he (x : Box 2) : g (pairs x) =
     g 0*(indicator x (false, false, ())) +
     g 1*(indicator x (true, false, ()) +
       indicator x (false, true, ())) +
     g 2*(indicator x (true, true, ())) := by
    rcases x with ⟨s0, s1, u⟩
    cases s0 <;> cases s1 <;>
      simp [indicator, same, pairs]
  simp only [he, total_plus, total_scale, c20, c21, c22, prof2, freq]

private theorem size2 (L : List (Box 2)) :
    L.length = c20 (prof2 L) + c21 (prof2 L) + c22 (prof2 L) := by
  simpa only [total_const, Nat.one_mul] using regroup2 L (fun _ => 1)

private def prof3 (L : List (Box 3)) : P3 :=
  (((freq L (false, false, false, ()), freq L (true, false, false, ())),
   (freq L (false, true, false, ()), freq L (true, true, false, ()))),
  ((freq L (false, false, true, ()), freq L (true, false, true, ())),
   (freq L (false, true, true, ()), freq L (true, true, true, ()))))

private theorem regroup3 (L : List (Box 3)) (g : Nat → Nat) :
    total L (fun x => g (pairs x)) =
      g 0*c30 (prof3 L) + g 1*c31 (prof3 L) + g 2*c32 (prof3 L) + g 3*c33 (prof3 L) := by
  have he (x : Box 3) : g (pairs x) =
     g 0*(indicator x (false, false, false, ())) +
     g 1*(indicator x (true, false, false, ()) +
       indicator x (false, true, false, ()) +
       indicator x (false, false, true, ())) +
     g 2*(indicator x (true, true, false, ()) +
       indicator x (true, false, true, ()) +
       indicator x (false, true, true, ())) +
     g 3*(indicator x (true, true, true, ())) := by
    rcases x with ⟨s0, s1, s2, u⟩
    cases s0 <;> cases s1 <;> cases s2 <;>
      simp [indicator, same, pairs]
  simp only [he, total_plus, total_scale, c30, c31, c32, c33, prof3, freq]

private theorem size3 (L : List (Box 3)) :
    L.length = c30 (prof3 L) + c31 (prof3 L) + c32 (prof3 L) + c33 (prof3 L) := by
  simpa only [total_const, Nat.one_mul] using regroup3 L (fun _ => 1)

/-- Pair-support histogram in binary mask order, first axis least significant. -/
def prof4 (L : List (Box 4)) : P4 :=
  ((((freq L (false, false, false, false, ()), freq L (true, false, false, false, ())),
   (freq L (false, true, false, false, ()), freq L (true, true, false, false, ()))),
  ((freq L (false, false, true, false, ()), freq L (true, false, true, false, ())),
   (freq L (false, true, true, false, ()), freq L (true, true, true, false, ())))),
  (((freq L (false, false, false, true, ()), freq L (true, false, false, true, ())),
   (freq L (false, true, false, true, ()), freq L (true, true, false, true, ()))),
  ((freq L (false, false, true, true, ()), freq L (true, false, true, true, ())),
   (freq L (false, true, true, true, ()), freq L (true, true, true, true, ())))))

private theorem regroup4 (L : List (Box 4)) (g : Nat → Nat) :
    total L (fun x => g (pairs x)) =
      g 0*c40 (prof4 L) + g 1*c41 (prof4 L) + g 2*c42 (prof4 L) + g 3*c43 (prof4 L) + g 4*c44 (prof4 L) := by
  have he (x : Box 4) : g (pairs x) =
     g 0*(indicator x (false, false, false, false, ())) +
     g 1*(indicator x (true, false, false, false, ()) +
       indicator x (false, true, false, false, ()) +
       indicator x (false, false, true, false, ()) +
       indicator x (false, false, false, true, ())) +
     g 2*(indicator x (true, true, false, false, ()) +
       indicator x (true, false, true, false, ()) +
       indicator x (false, true, true, false, ()) +
       indicator x (true, false, false, true, ()) +
       indicator x (false, true, false, true, ()) +
       indicator x (false, false, true, true, ())) +
     g 3*(indicator x (true, true, true, false, ()) +
       indicator x (true, true, false, true, ()) +
       indicator x (true, false, true, true, ()) +
       indicator x (false, true, true, true, ())) +
     g 4*(indicator x (true, true, true, true, ())) := by
    rcases x with ⟨s0, s1, s2, s3, u⟩
    cases s0 <;> cases s1 <;> cases s2 <;> cases s3 <;>
      simp [indicator, same, pairs]
  simp only [he, total_plus, total_scale, c40, c41, c42, c43, c44, prof4, freq]

private theorem size4 (L : List (Box 4)) :
    L.length = c40 (prof4 L) + c41 (prof4 L) + c42 (prof4 L) + c43 (prof4 L) + c44 (prof4 L) := by
  simpa only [total_const, Nat.one_mul] using regroup4 L (fun _ => 1)

private theorem valid2 {L : List (Box 2)} (h : Double L) : ok2 (prof2 L) := by
  have hv := volume h
  rw [regroup2 L (fun j => 2^j)] at hv
  have hl := cert2.sound h
  rw [size2] at hl
  simp only [c20, c21, c22] at hv hl
  unfold ok2
  rw [Nat.mul_add, Nat.one_mul, ← Nat.add_assoc (prof2 L).1.1] at hv
  rw [← Nat.add_assoc _ (prof2 L).1.2] at hl
  exact ⟨hv, hl, fun z => ⟨parity h 0 z, parity h 1 z⟩⟩

private theorem proj30 {L : List (Box 3)} (h : Double L) :
    projection3 (l300 (prof3 L)) (l301 (prof3 L)) := by
    let h₀ := valid2 (restrict_double (d := 2) h 0 0)
    let h₁ := valid2 (restrict_double (d := 2) h 0 1)
    let h₂ := valid2 (restrict_double (d := 2) h 0 2)
    exact ⟨_, _, _, h₀, h₁, h₂,
      project (d := 2) L 0 (false, false, ()),
      project (d := 2) L 0 (true, false, ()),
      project (d := 2) L 0 (false, true, ()),
      project (d := 2) L 0 (true, true, ())⟩

private theorem proj31 {L : List (Box 3)} (h : Double L) :
    projection3 (l310 (prof3 L)) (l311 (prof3 L)) := by
    let h₀ := valid2 (restrict_double (d := 2) h 1 0)
    let h₁ := valid2 (restrict_double (d := 2) h 1 1)
    let h₂ := valid2 (restrict_double (d := 2) h 1 2)
    exact ⟨_, _, _, h₀, h₁, h₂,
      project (d := 2) L 1 (false, false, ()),
      project (d := 2) L 1 (true, false, ()),
      project (d := 2) L 1 (false, true, ()),
      project (d := 2) L 1 (true, true, ())⟩

private theorem proj32 {L : List (Box 3)} (h : Double L) :
    projection3 (l320 (prof3 L)) (l321 (prof3 L)) := by
    let h₀ := valid2 (restrict_double (d := 2) h 2 0)
    let h₁ := valid2 (restrict_double (d := 2) h 2 1)
    let h₂ := valid2 (restrict_double (d := 2) h 2 2)
    exact ⟨_, _, _, h₀, h₁, h₂,
      project (d := 2) L 2 (false, false, ()),
      project (d := 2) L 2 (true, false, ()),
      project (d := 2) L 2 (false, true, ()),
      project (d := 2) L 2 (true, true, ())⟩


private theorem valid3 {L : List (Box 3)} (h : Double L) : ok3 (prof3 L) := by
  have hv := volume h
  rw [regroup3 L (fun j => 2^j)] at hv
  have hl := cert3.sound h
  rw [size3] at hl
  have test (f m : List Nat) := layer_sum h f m
  simp only [regroup3 L (costs 3 0 _ _)] at test
  let x := prof3 L
  have h2 : 1080 ≤ 180*c30 x + 200*c31 x + 120*c32 x + 0*c33 x := test [0,0,2] [0,5]
  have h3 : 60 ≤ 30*c30 x + 20*c31 x + 0*c32 x + 0*c33 x := test [0,0,0,1] []
  unfold x at h2 h3
  unfold ok3
  have haux (a b c d : Nat)
    (a₂ : 1080 ≤ 180*a + 200*b + 120*c + 0*d) (a₃ : 60 ≤ 30*a + 20*b + 0*c + 0*d) :
    54 ≤ 9*a + 10*b + 6*c ∧ 6 ≤ 3*a + 2*b := by omega
  rw [Nat.pow_zero, Nat.one_mul] at hv
  obtain ⟨e,f⟩ := haux _ _ _ _ h2 h3
  exact ⟨hv, hl, e, f, proj30 h, proj31 h, proj32 h⟩

private theorem proj40 {L : List (Box 4)} (h : Double L) :
    projection4 (l400 (prof4 L)) (l401 (prof4 L)) := by
    let h₀ := valid3 (restrict_double (d := 3) h 0 0)
    let h₁ := valid3 (restrict_double (d := 3) h 0 1)
    let h₂ := valid3 (restrict_double (d := 3) h 0 2)
    exact ⟨_, _, _, h₀, h₁, h₂,
      project (d := 3) L 0 (false, false, false, ()),
      project (d := 3) L 0 (true, false, false, ()),
      project (d := 3) L 0 (false, true, false, ()),
      project (d := 3) L 0 (true, true, false, ()),
      project (d := 3) L 0 (false, false, true, ()),
      project (d := 3) L 0 (true, false, true, ()),
      project (d := 3) L 0 (false, true, true, ()),
      project (d := 3) L 0 (true, true, true, ())⟩

private theorem proj41 {L : List (Box 4)} (h : Double L) :
    projection4 (l410 (prof4 L)) (l411 (prof4 L)) := by
    let h₀ := valid3 (restrict_double (d := 3) h 1 0)
    let h₁ := valid3 (restrict_double (d := 3) h 1 1)
    let h₂ := valid3 (restrict_double (d := 3) h 1 2)
    exact ⟨_, _, _, h₀, h₁, h₂,
      project (d := 3) L 1 (false, false, false, ()),
      project (d := 3) L 1 (true, false, false, ()),
      project (d := 3) L 1 (false, true, false, ()),
      project (d := 3) L 1 (true, true, false, ()),
      project (d := 3) L 1 (false, false, true, ()),
      project (d := 3) L 1 (true, false, true, ()),
      project (d := 3) L 1 (false, true, true, ()),
      project (d := 3) L 1 (true, true, true, ())⟩

private theorem proj42 {L : List (Box 4)} (h : Double L) :
    projection4 (l420 (prof4 L)) (l421 (prof4 L)) := by
    let h₀ := valid3 (restrict_double (d := 3) h 2 0)
    let h₁ := valid3 (restrict_double (d := 3) h 2 1)
    let h₂ := valid3 (restrict_double (d := 3) h 2 2)
    exact ⟨_, _, _, h₀, h₁, h₂,
      project (d := 3) L 2 (false, false, false, ()),
      project (d := 3) L 2 (true, false, false, ()),
      project (d := 3) L 2 (false, true, false, ()),
      project (d := 3) L 2 (true, true, false, ()),
      project (d := 3) L 2 (false, false, true, ()),
      project (d := 3) L 2 (true, false, true, ()),
      project (d := 3) L 2 (false, true, true, ()),
      project (d := 3) L 2 (true, true, true, ())⟩

private theorem proj43 {L : List (Box 4)} (h : Double L) :
    projection4 (l430 (prof4 L)) (l431 (prof4 L)) := by
    let h₀ := valid3 (restrict_double (d := 3) h 3 0)
    let h₁ := valid3 (restrict_double (d := 3) h 3 1)
    let h₂ := valid3 (restrict_double (d := 3) h 3 2)
    exact ⟨_, _, _, h₀, h₁, h₂,
      project (d := 3) L 3 (false, false, false, ()),
      project (d := 3) L 3 (true, false, false, ()),
      project (d := 3) L 3 (false, true, false, ()),
      project (d := 3) L 3 (true, true, false, ()),
      project (d := 3) L 3 (false, false, true, ()),
      project (d := 3) L 3 (true, false, true, ()),
      project (d := 3) L 3 (false, true, true, ()),
      project (d := 3) L 3 (true, true, true, ())⟩


theorem valid4 {L : List (Box 4)} (h : Double L) (hm : L.length = 21) :
    ok4 (prof4 L) := by
  have hv := volume h
  rw [regroup4 L (fun j => 2^j)] at hv
  rw [size4] at hm
  have test (f m : List Nat) := layer_sum h f m
  simp only [regroup4 L (costs 4 0 _ _)] at test
  let x := prof4 L
  have h1 : 12960 ≤ 720*c40 x + 960*c41 x + 1040*c42 x + 720*c43 x + 0*c44 x :=
    test [0,0,4] [0,5]
  have h2 : 6480 ≤ 360*c40 x + 480*c41 x + 480*c42 x + 400*c43 x + 0*c44 x :=
    test [0,0,2] [0,5]
  have h3 : 1440 ≤ 240*c40 x + 240*c41 x + 120*c42 x + 0*c43 x + 0*c44 x :=
    test [0,0,0,2] [0,0,5]
  have h4 : 60 ≤ 30*c40 x + 20*c41 x + 0*c42 x + 0*c43 x + 0*c44 x :=
    test [0,0,0,0,1] []
  unfold x at h1 h2 h3 h4
  unfold ok4
  have haux (a b c d e : Nat)
    (a₁ : 12960 ≤ 720*a + 960*b + 1040*c + 720*d + 0*e)
    (a₂ : 6480 ≤ 360*a + 480*b + 480*c + 400*d + 0*e)
    (a₃ : 1440 ≤ 240*a + 240*b + 120*c + 0*d + 0*e)
    (a₄ : 60 ≤ 30*a + 20*b + 0*c + 0*d + 0*e) :
    162 ≤ 9*a + 12*b + 13*c + 9*d ∧ 162 ≤ 9*a + 12*b + 12*c + 10*d ∧
    12 ≤ 2*a + 2*b + c ∧ 6 ≤ 3*a + 2*b := by omega
  rw [Nat.pow_zero, Nat.one_mul] at hv
  obtain ⟨e,f,g,k⟩ := haux _ _ _ _ _ h1 h2 h3 h4
  exact ⟨hv, hm, e, f, g, k, proj40 h, proj41 h, proj42 h, proj43 h⟩

theorem to_shape (g : ∀ x, ok4 x →
    c40 x = 0 ∧ c41 x = 9 ∧ c42 x = 0 ∧ c43 x = 6 ∧ c44 x = 6) : OptimalShape := by
  intro L h hl f
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := g _ (valid4 h hl)
  rw [regroup4, h₀, h₁, h₂, h₃, h₄]
  omega

end Ternary.Support
