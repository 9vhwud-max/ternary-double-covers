import Ternary.LocalMask
import Ternary.OuterLocal

/-! Split the grid into exterior activity, whole clean fibres, and
the residual part. Only the residual part needs a width-five estimate. -/
namespace Ternary.Active.Refine.Cascade
open Chart Lower
variable {d m : Nat} {L : List (Box d)} {A : Fin d → Prop} {K : Window d → Nat}

/-- Localized width-four balance on an exterior-active set. -/
theorem Outer.local_four (cov : Double L) (hw : ∀ i, A i → sumI (band L A i) ≤ 4)
    (K : Window d → Nat) (onA : ∀ x, K x ≠ 0 → active L A x = 1)
    (stable : Outer.Stable L A K) :
    census 1 1 K ≤ subtotal K (count L) := by
  have e : (fun x => K x * active L A x) = K := by
    funext x
    by_cases p : K x = 0
    · simp [p]
    rw [onA x p,Nat.mul_one]
  have q := Outer.four_balance cov hw K stable
  rw [e,show subtotal K (active L A) = census 1 1 K by unfold subtotal; rw [e]] at q
  omega

noncomputable def remaining (L : List (Box d)) (A : Fin d → Prop)
    (K : Window d → Nat) (x : Window d) := Y L A x - K x

private theorem mask_of (A : Fin d → Prop) :
    ∃ a : Word Bool d, Active.marked a = size A ∧ ∀ i, axis a i = true ↔ ¬ A i := by
  classical
  induction d with
  | zero => exact ⟨(),rfl,fun i => Fin.elim0 i⟩
  | succ n ih =>
    let B := fun i : Fin n => A i.succ
    obtain ⟨b,s,e⟩ := ih B
    refine ⟨(if ¬ A 0 then true else false,b),?_,?_⟩
    · change (if (if ¬ A 0 then true else false) then 1 else 0) + Active.marked b =
        (if ¬ A 0 then 1 else 0) + size B
      by_cases z : A 0 <;> simp [z,s]
    intro i
    cases i using Fin.cases with
    | zero =>
      change (if ¬ A 0 then true else false) = true ↔ ¬ A 0
      simp
    | succ i => exact e i

/-- A modular price on complete fibres does not require the exterior
fields to vanish elsewhere. -/
theorem whole_cost (cov : Double L) {r : Nat}
    (price : ∀ l : List (Box r), Modular l → m ≤ l.length) (sz : size A = r)
    (sub : ∀ x, K x ≤ Y L A x)
    (fixed : ∀ i, ¬A i → ∀ x u, K (put x i u) = K x) :
    m * census 1 1 K ≤ 2^r * subtotal K (count L) := by
  obtain ⟨a,s,e⟩ := mask_of A
  refine local_mask price a (s.trans sz) (fun i h => fixed i ((e i).mp h)) ?_
  intro x p hc
  have y : Y L A x = 1 := by
    have := sub x
    have := outside_odd (L:=L) (A:=A) x
    omega
  have t (i) : term L x i % 2 = (0:Nat)%2 := by
    unfold term; split
    · rename_i z
      have no : field L i x % 2 ≠ 1 := by
        intro g
        exact hc i ((e i).mpr (fun a => Y_eq.mp y ⟨i,a,g⟩)) z
      omega
    rfl
  have h : carry L x = 0 := by
    have q := mod_sum (g:=fun _ => 0) t
    rw [sumI_zero] at q
    exact q
  have a : count L x % 4 + 2*carry L x = 2 := carry_formula cov x
  omega

private theorem partition_sum {X Z : Window d → Nat} (a : ∀ x, X x + Z x = 1) :
    census 1 1 X + census 1 1 Z = 4^d ∧
    subtotal X (count L) + subtotal Z (count L) = 2^d * L.length := by
  constructor
  · rw [←census_add,funext a,census_const,Nat.one_mul]
  unfold subtotal
  rw [←census_add]
  simp only [←Nat.add_mul,a,Nat.one_mul,census_count]

theorem inside_bound {r : Nat} (sz : size A = r) (i : Fin d) (_a : ¬A i) :
    sumI (band L (fun j => ¬A j) i) ≤ r := by
  rw [←sz]
  apply sumI_mono
  intro j
  unfold band
  split
  · unfold component
    split <;> omega
  omega

theorem odd_stable (sink : ∀ i j, ¬A i → A j → ¬ changes L i j)
    (fixed : ∀ i, ¬A i → ∀ x u, K (put x i u) = K x) :
    ∀ i, ¬ A i → ∀ x, field L i x % 2 = 1 → ∀ u,
      remaining L A K (put x i u) = remaining L A K x := by
  classical
  intro i a x g u
  have eq (j) (jA : A j) : field L j (put x i u) % 2 = field L j x % 2 :=
    Classical.byContradiction fun z => sink i j a jA ⟨x,u,g,z⟩
  have iff : (∃ j, A j ∧ field L j (put x i u) % 2 = 1) ↔
      (∃ j, A j ∧ field L j x % 2 = 1) := by
    constructor
    · rintro ⟨j,a,o⟩; exact ⟨j,a,(eq j a).symm.trans o⟩
    rintro ⟨j,a,o⟩; exact ⟨j,a,(eq j a).trans o⟩
  simp only [remaining,Y,active,iff,fixed i a x u]

private theorem eligible_remain (cov : Double L) (x : Window d)
    (nz : remaining L A K x ≠ 0) (z : count L x = 0) :
    ∃ i, ¬ A i ∧ field L i x % 2 = 1 := by
  have n : Y L A x = 1 := by
    have := outside_odd (L:=L) (A:=A) x
    unfold remaining at nz
    omega
  obtain ⟨i,_,v⟩ := starred cov z
  exact ⟨i,fun a => Y_eq.mp n ⟨i,a,v⟩,v⟩

theorem joint_mask (cov : Double L) (hw : ∀ i, A i → sumI (band L A i) ≤ 4)
    (five : size A = 5)
    (inside : ∀ i, ¬A i → sumI (band L (fun j => ¬A j) i) ≤ 5)
    (sub : ∀ x, K x ≤ Y L A x)
    (fixed : ∀ i, ¬A i → ∀ x u, K (put x i u) = K x)
    (st : Outer.Stable L (fun j => ¬A j) (remaining L A K)) :
    352 * 4^d + 77 * census 1 1 K ≤
      352 * (2^d * L.length) + 32 * census 1 1 (remaining L A K) := by
  have k := whole_cost cov (fun _ => Modular.five) five sub fixed
  have x := Outer.four cov hw
  have z := Outer.local_five cov inside (remaining L A K) (eligible_remain cov) st
  have sum (c) : K c + remaining L A K c = Y L A c := Nat.add_sub_of_le (sub c)
  have one := congrArg (census 1 1) (funext sum)
  rw [census_add] at one
  have two : subtotal K (count L) + subtotal (remaining L A K) (count L) =
      subtotal (Y L A) (count L) := by
    unfold subtotal; rw [←census_add]; simp only [←Nat.add_mul,sum]
  obtain ⟨a,b⟩ := partition_sum (L:=L) (outside_odd (L:=L) (A:=A))
  omega

theorem joint_sink (cov : Double L) (hw : ∀ i, A i → sumI (band L A i) ≤ 4)
    (five : size A = 5)
    (inside : ∀ i, ¬A i → sumI (band L (fun j => ¬A j) i) ≤ 5)
    (sink : ∀ i j, ¬A i → A j → ¬ changes L i j)
    (sub : ∀ x, K x ≤ Y L A x)
    (fixed : ∀ i, ¬A i → ∀ x u, K (put x i u) = K x) :
    352 * 4^d + 77 * census 1 1 K ≤
      352 * (2^d * L.length) + 32 * census 1 1 (remaining L A K) := by
  classical
  apply joint_mask cov hw five inside sub fixed
  exact fun i x p => odd_stable sink fixed i p.1.1 x p.1.2.1

private theorem invariant (fixed : ∀ i, ¬ A i → ∀ x u, active L A (put x i u) = active L A x)
    (i) (a : ¬A i) (x) (u) : Y L A (put x i u) = Y L A x := by
  simp only [Y,fixed i a x u]

theorem joint_five (cov : Double L) (hw : ∀ i, A i → sumI (band L A i) ≤ 4)
    (five : size A = 5)
    (fixed : ∀ i, ¬ A i → ∀ x u, active L A (put x i u) = active L A x) :
    32 * 4^d + 7 * census 1 1 (Y L A) ≤ 32 * (2^d * L.length) := by
  have k := whole_cost cov (fun _ => Modular.five) five (fun _ => Nat.le_refl _) (invariant fixed)
  have x := Outer.four cov hw
  obtain ⟨a,b⟩ := partition_sum (L:=L) (outside_odd (L:=L) (A:=A))
  omega

theorem joint_six (cov : Double L) (hw : ∀ i, A i → sumI (band L A i) ≤ 4)
    (six : size A = 6)
    (fixed : ∀ i, ¬ A i → ∀ x u, active L A (put x i u) = active L A x) :
    8 * 4^d + census 1 1 (Y L A) ≤ 8 * (2^d * L.length) := by
  have k := whole_cost cov (fun _ => Modular.six) six (fun _ => Nat.le_refl _) (invariant fixed)
  have x := Outer.four cov hw
  obtain ⟨a,b⟩ := partition_sum (L:=L) (outside_odd (L:=L) (A:=A))
  omega

theorem seven_cost (cov : Double L) (sz : size A ≤ 7)
    (fixed : ∀ i, ¬ A i → ∀ x u, active L A (put x i u) = active L A x) :
    133 * census 1 1 (Y L A) ≤ 128 * subtotal (Y L A) (count L) := by
  have f {m r : Nat} (p : ∀ l : List (Box r), Modular l → m ≤ l.length)
      (s : size A = r) := whole_cost cov p s (fun _ => Nat.le_refl _) (invariant fixed)
  have z : ∀ l : List (Box 0), Modular l → 2 ≤ l.length := by
    intro l h
    have c := h ()
    have e : vol (d:=0) () = (fun _ : Box 0 => 1) := by funext; rfl
    rw [e,total_const,Nat.one_mul] at c
    omega
  rcases (show size A = 0 ∨ size A = 1 ∨ size A = 2 ∨ size A = 3 ∨ size A = 4 ∨
      size A = 5 ∨ size A = 6 ∨ size A = 7 by omega) with s|s|s|s|s|s|s|s
  · have := f z s; omega
  · have := f (fun _ => Modular.sound cert1) s; omega
  · have := f (fun _ => Modular.sound cert2) s; omega
  · have := f (fun _ => Modular.sound cert3) s; omega
  · have := f (fun _ => Modular.four) s; omega
  · have := f (fun _ => Modular.five) s; omega
  · have := f (fun _ => Modular.six) s; omega
  have := f (fun _ => Modular.seven) s; omega

theorem joint_seven (cov : Double L) (hw : ∀ i, A i → sumI (band L A i) ≤ 4)
    (sz : size A ≤ 7)
    (fixed : ∀ i, ¬ A i → ∀ x u, active L A (put x i u) = active L A x) :
    128 * 4^d + 5 * census 1 1 (Y L A) ≤ 128 * (2^d * L.length) := by
  have k := seven_cost cov sz fixed
  have x := Outer.four cov hw
  obtain ⟨a,b⟩ := partition_sum (L:=L) (outside_odd (L:=L) (A:=A))
  omega

/-- The whole fibre at fixed exterior coordinates lies in Y. -/
noncomputable def Key (L : List (Box d)) (A : Fin d → Prop) (x : Window d) : Nat := by
  classical
  exact if ∀ y, (∀ j, A j → axis y j = axis x j) → active L A y = 0 then 1 else 0

/-- The part of Y in fibres admitting at least one exterior-active word. -/
noncomputable def mixed (L : List (Box d)) (A : Fin d → Prop) :=
  remaining L A (Key L A)

theorem key_sub (L : List (Box d)) (A : Fin d → Prop) (x : Window d) :
    Key L A x ≤ Y L A x := by
  unfold Key
  split
  · rename_i clean
    rw [Y,clean x (fun _ _ => rfl)]
    decide
  omega

theorem key_fixed (L : List (Box d)) (A : Fin d → Prop) (i : Fin d) (a : ¬A i)
    (x : Window d) (u : Cut) : Key L A (put x i u) = Key L A x := by
  classical
  have f (y : Window d) :
      (∀ j, A j → axis y j = axis (put x i u) j) ↔ (∀ j, A j → axis y j = axis x j) := by
    have eq (j) (b : A j) := axis_put_other x i j u (show i ≠ j from fun e => a (e ▸ b))
    exact ⟨fun h j b => (h j b).trans (eq j b),
      fun h j b => (h j b).trans (eq j b).symm⟩
  simp only [Key,f]

theorem mixed_iff {x : Window d} : mixed L A x ≠ 0 ↔
    Y L A x = 1 ∧ ∃ y, (∀ j, A j → axis y j = axis x j) ∧ active L A y = 1 := by
  classical
  have b := outside_odd (L:=L) (A:=A) x
  unfold mixed remaining Key
  split
  · rename_i z
    constructor
    · intro; omega
    rintro ⟨_,y,v,w⟩
    have := z y v
    omega
  rename_i p
  constructor
  · intro
    refine ⟨by omega,?_⟩
    apply Classical.byContradiction
    intro no
    apply p
    intro y v
    have t : active L A y ≠ 1 := fun g => no ⟨y,v,g⟩
    have := outside_odd (L:=L) (A:=A) y
    omega
  rintro ⟨e,_⟩
  omega

theorem joint_mixed (cov : Double L) (hw : ∀ i, A i → sumI (band L A i) ≤ 4)
    (five : size A = 5)
    (inside : ∀ i, ¬A i → sumI (band L (fun j => ¬A j) i) ≤ 5)
    (sink : ∀ i j, ¬A i → A j → ¬ changes L i j) :
    352 * 4^d + 77 * census 1 1 (Y L A) ≤
      352 * (2^d * L.length) + 109 * census 1 1 (mixed L A) := by
  have q := joint_sink cov hw five inside sink (key_sub L A) (key_fixed L A)
  have f (x) : Key L A x + mixed L A x = Y L A x := Nat.add_sub_of_le (key_sub L A x)
  have h := congrArg (census 1 1) (funext f)
  rw [census_add] at h
  unfold mixed at *
  omega

theorem mixed_majority (cov : Double L) (hw : ∀ i, A i → sumI (band L A i) ≤ 4)
    (five : size A = 5)
    (inside : ∀ i, ¬A i → sumI (band L (fun j => ¬A j) i) ≤ 5)
    (sink : ∀ i j, ¬A i → A j → ¬ changes L i j) (small : L.length < 2^d) :
    77 * census 1 1 (Y L A) < 109 * census 1 1 (mixed L A) := by
  have q := joint_mixed cov hw five inside sink
  have b := Nat.mul_lt_mul_of_pos_left small (Nat.two_pow_pos d)
  rw [←Nat.mul_pow,show 2*2=4 by decide] at b
  omega

theorem mixed_sink (cov : Double L) (hw : ∀ i, A i → sumI (band L A i) ≤ 4)
    (five : size A = 5) (sink : ∀ i j, ¬A i → A j → ¬ changes L i j)
    (small : L.length < 2^d) :
    77 * census 1 1 (Y L A) < 109 * census 1 1 (mixed L A) :=
  mixed_majority cov hw five (inside_bound five) sink small

private theorem remit_all (cov : Double L) (hw : ∀ i, A i → sumI (band L A i) ≤ 5) :
    60 * census 1 1 (active L A) + census 1 1 (Outer.bonus L A) =
      60 * subtotal (active L A) (count L) + census 1 1 (Outer.tax L A) := by
  simpa only [subtotal,Nat.one_mul] using Outer.balance cov hw (fun _ => 1) (fun _ _ _ _ => rfl)

private theorem mixed_parts (L : List (Box d)) (A : Fin d → Prop) :
    census 1 1 (Key L A) + census 1 1 (mixed L A) = census 1 1 (Y L A) ∧
    subtotal (Key L A) (count L) + subtotal (mixed L A) (count L) = subtotal (Y L A) (count L) := by
  have f (x) : Key L A x + mixed L A x = Y L A x := Nat.add_sub_of_le (key_sub L A x)
  constructor
  · rw [←census_add,funext f]
  unfold subtotal; rw [←census_add]; simp only [←Nat.add_mul,f]

theorem taxed_five (cov : Double L) (hw : ∀ i, A i → sumI (band L A i) ≤ 5)
    (five : size A = 5) (sink : ∀ i j, ¬A i → A j → ¬ changes L i j) :
    5280 * 4^d + 1155 * census 1 1 (Y L A) + 88 * census 1 1 (Outer.bonus L A) ≤
      5280 * (2^d * L.length) + 1635 * census 1 1 (mixed L A) + 88 * census 1 1 (Outer.tax L A) := by
  have z := Outer.local_five cov (inside_bound five) (mixed L A) (eligible_remain cov)
    (fun i x p => odd_stable sink (key_fixed L A) i p.1.1 x p.1.2.1)
  have k := whole_cost cov (fun _ => Modular.five) five (key_sub L A) (key_fixed L A)
  have x := remit_all cov hw
  obtain ⟨a,b⟩ := partition_sum (L:=L) (outside_odd (L:=L) (A:=A))
  obtain ⟨c,e⟩ := mixed_parts L A
  omega

private theorem residual_pay {s : Nat} (cov : Double L) (sz : size A = s+1)
    (sink : ∀ i j, ¬A i → A j → ¬ changes L i j) :
    9 * census 1 1 (mixed L A) ≤ (6+s) * subtotal (mixed L A) (count L) := by
  let R := mixed L A
  let S := fun j => ¬A j
  let w := fun x => R x * active L S x
  have p := pay cov S R (odd_stable sink (key_fixed L A)) (inside_bound sz)
  have q (x) : 18 * R x + (6+4*s) * (w x * occupied L x) ≤
      2 * (6+s) * (R x * count L x) + 18 * (w x * emptyAt L x) := by
    by_cases nz : R x = 0
    · simp [w,nz]
    by_cases z : count L x = 0
    · have e : active L S x = 1 := ite_eq_left (eligible_remain cov x nz z)
      simp [w,e,occupied,emptyAt,z]
    have a : 2 ≤ count L x := by
      have c : count L x % 4 + 2 * carry L x = 2 := carry_formula cov x
      omega
    have b := Nat.mul_le_mul_left (2*(6+s)) (Nat.mul_le_mul_left (R x) a)
    have e : w x ≤ R x := by
      have h := outside_odd (L:=L) (A:=S) x
      exact Nat.le_trans (Nat.mul_le_mul_left _ (show active L S x ≤ 1 by omega)) (Nat.le_of_eq (Nat.mul_one _))
    have t := Nat.mul_le_mul_left (6+4*s) e
    simp only [occupied,emptyAt,ite_eq_right z,Nat.mul_one,Nat.mul_zero,Nat.add_zero]
    apply Nat.le_trans _ b
    apply Nat.le_trans (Nat.add_le_add_left t _)
    rw [←Nat.add_mul,Nat.mul_comm (R x) 2,←Nat.mul_assoc]
    exact Nat.le_of_eq (congrArg (fun a => a * R x) (show 18+(6+4*s) = 2*(6+s)*2 by omega))
  have c := census_mono 1 1 q
  simp only [census_add,census_mul] at c
  change 9 * subtotal w (emptyAt L) ≤ (3+2*s) * subtotal w (occupied L) at p
  unfold subtotal at p
  rw [Nat.mul_assoc] at c
  change 9 * census 1 1 R ≤ (6+s) * census 1 1 (fun x => R x * count L x)
  rw [Nat.add_mul] at p
  rw [Nat.add_mul (6:Nat) (4*s),Nat.mul_assoc 4] at c
  rw [Nat.mul_assoc 2 s] at p
  omega

theorem taxed_six (cov : Double L) (hw : ∀ i, A i → sumI (band L A i) ≤ 5)
    (six : size A = 6) (sink : ∀ i j, ¬A i → A j → ¬ changes L i j) :
    1320 * 4^d + 165 * census 1 1 (Y L A) + 22 * census 1 1 (Outer.bonus L A) ≤
      1320 * (2^d * L.length) + 405 * census 1 1 (mixed L A) + 22 * census 1 1 (Outer.tax L A) := by
  have z := residual_pay (s:=5) cov six sink
  have k := whole_cost cov (fun _ => Modular.six) six (key_sub L A) (key_fixed L A)
  have x := remit_all cov hw
  obtain ⟨a,b⟩ := partition_sum (L:=L) (outside_odd (L:=L) (A:=A))
  obtain ⟨c,e⟩ := mixed_parts L A
  omega

theorem taxed_seven (cov : Double L) (hw : ∀ i, A i → sumI (band L A i) ≤ 5)
    (seven : size A = 7) (sink : ∀ i j, ¬A i → A j → ¬ changes L i j) :
    1920 * 4^d + 75 * census 1 1 (Y L A) + 32 * census 1 1 (Outer.bonus L A) ≤
      1920 * (2^d * L.length) + 555 * census 1 1 (mixed L A) + 32 * census 1 1 (Outer.tax L A) := by
  have z := residual_pay (s:=6) cov seven sink
  have k := whole_cost cov (fun _ => Modular.seven) seven (key_sub L A) (key_fixed L A)
  have x := remit_all cov hw
  obtain ⟨a,b⟩ := partition_sum (L:=L) (outside_odd (L:=L) (A:=A))
  obtain ⟨c,e⟩ := mixed_parts L A
  omega

private theorem unpaid_zero (cov : Double L) (hw : ∀ i, A i → sumI (band L A i) ≤ 4) :
    census 1 1 (Outer.tax L A) = 0 := by
  rw [funext (Outer.tax_free cov hw),census_const,Nat.zero_mul]

theorem mixed_six (cov : Double L) (hw : ∀ i, A i → sumI (band L A i) ≤ 4)
    (six : size A = 6) (sink : ∀ i j, ¬A i → A j → ¬ changes L i j)
    (small : L.length < 2^d) :
    11 * census 1 1 (Y L A) < 27 * census 1 1 (mixed L A) := by
  have q := taxed_six cov (fun i a => Nat.le_trans (hw i a) (by decide)) six sink
  rw [unpaid_zero cov hw] at q
  have b := Nat.mul_lt_mul_of_pos_left small (Nat.two_pow_pos d)
  rw [←Nat.mul_pow,show 2*2=4 by decide] at b
  omega

theorem mixed_seven (cov : Double L) (hw : ∀ i, A i → sumI (band L A i) ≤ 4)
    (seven : size A = 7) (sink : ∀ i j, ¬A i → A j → ¬ changes L i j)
    (small : L.length < 2^d) :
    5 * census 1 1 (Y L A) < 37 * census 1 1 (mixed L A) := by
  have q := taxed_seven cov (fun i a => Nat.le_trans (hw i a) (by decide)) seven sink
  rw [unpaid_zero cov hw] at q
  have b := Nat.mul_lt_mul_of_pos_left small (Nat.two_pow_pos d)
  rw [←Nat.mul_pow,show 2*2=4 by decide] at b
  omega

end Ternary.Active.Refine.Cascade
