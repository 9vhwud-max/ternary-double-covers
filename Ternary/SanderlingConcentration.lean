import Ternary.SanderlingBudget

namespace Ternary.Sanderling
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Plover Merganser
variable {d a b r t k : Nat} {U V f g : Weight d}

/-! Converting a difference into two weighted products. -/

section
theorem steps (a y z : Nat) (h : y+z≤b) :
    a^z*up a b (y+z) = (a+1)^z*up a b y := by
  induction z with
  | zero => simp
  | succ t ih =>
    rw [Nat.pow_succ,Nat.pow_succ, Nat.mul_assoc, ←Nat.add_assoc,
      step a (y+t) b (by omega)]
    have := congrArg (fun t => (a+1)*t) (ih (by omega))
    grind

theorem crossed (ha : 0<a) {x y : Nat} (hx : x≤b) (k : Nat) :
    2^k*norm a b*(x-y-a*k) ≤ a*up a b x*down a b y := by
  by_cases hh : y+a*k≤x
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hh
    have hu := steps a y (a*k+t) (b:=b) (by omega)
    rw [←Nat.add_assoc,Nat.pow_add,Nat.pow_add] at hu
    have hl : t*a^t ≤ a*(a+1)^t :=
      Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)) (lower_pow a t)
    have hv := Nat.mul_le_mul (double_pow a ha k) hl
    have hp := Nat.mul_le_mul_right (norm a b) hv
    have he := congrArg (fun r => a*r*down a b y) hu
    have hf := congrArg (fun r => a*((a+1)^(a*k)*(a+1)^t)*r)
      (same a (b:=b) (show y≤b by omega))
    rw [show y+a*k+t-y-a*k=t by omega]
    apply Nat.le_of_mul_le_mul_left _
      (show 0<a^(a*k)*a^t from Nat.mul_pos (Nat.pow_pos ha) (Nat.pow_pos ha))
    grind
  · rw [Nat.sub_eq_zero_of_le (by omega)]
    simp

theorem difference (ha : 0<a) {x y : Nat} (hx : x≤b) (hy : y≤b) (k : Nat) :
    2^k*norm a b*gap x y ≤
      2^k*norm a b*(a*k)+a*(up a b x*down a b y+down a b x*up a b y) := by
  have hp : gap x y≤a*k+(x-y-a*k)+(y-x-a*k) := by unfold gap; omega
  have := Nat.mul_le_mul_left (2^k*norm a b) hp
  have := crossed ha (y:=y) hx k
  have := crossed ha (y:=x) hy k
  grind

/-- Integrating twice also allows comparison with the mean
without any rounding or choice of a median. -/
def spread (U f : Weight d) (v : Window d) :=
  gap (mass U*f v) (acc U f)
theorem mean_gap (U f : Weight d) (v : Window d) :
    spread U f v ≤ acc U (fun y => gap (f v) (f y)) := by
  have hl := acc_mono U (f:=fun _ => f v)
    (g:=fun y => f y+gap (f v) (f y)) (by intro; unfold gap; omega)
  have hh := acc_mono U (f:=f)
    (g:=fun y => f v+gap (f v) (f y)) (by intro; unfold gap; omega)
  rw [acc_const,Nat.mul_comm (f v),acc_add] at hl
  rw [acc_add,acc_const,Nat.mul_comm (f v)] at hh
  unfold spread gap
  unfold gap at *
  omega
end

/-! A bounded differences inequality centred at the true mean. -/

section
def tail (t : Nat) (U f : Weight d) (v : Window d) :=
  if t*mass U<spread U f v then 1 else 0

theorem bad (ha : 0<a) (k : Nat) (U : Weight d) (h : ∀ x, f x≤b) (v : Window d) :
    2^k*norm a b*mass U*tail (a*(k+1)) U f v ≤
      up a b (f v)*acc U (fun y => down a b (f y))+
      down a b (f v)*acc U (fun y => up a b (f y)) := by
  unfold tail
  split
  · next hl =>
    have q := acc_mono U (fun y => difference ha (h v) (h y) k)
    rw [acc_mul,acc_add,acc_const,acc_mul,acc_add,acc_mul,acc_mul] at q
    have hw := Nat.le_trans (Nat.le_of_lt hl) (mean_gap U f v)
    have := Nat.mul_le_mul_left (2^k*norm a b) hw
    apply Nat.le_of_mul_le_mul_left _ ha
    grind
  · simp

theorem aggregate (ha : 0<a) (k : Nat) (U : Weight d) (h : ∀ x, f x≤b) :
    2^k*norm a b*mass U*acc U (tail (a*(k+1)) U f) ≤
       2*(acc U (fun y => up a b (f y))*acc U (fun y => down a b (f y))) := by
  have hh := acc_mono U (bad ha k U h)
  have right (n : Nat) (V : Weight d) :
      acc U (fun v => V v*n) = n*acc U V := by
    simp only [Nat.mul_comm _ n]
    exact acc_mul U V n
  rw [acc_mul,acc_add,right,right] at hh
  grind

theorem finish {D U H A B z : Nat} (hD : 0<D) (hU : 0<U) (hA : 0<A)
    (he : B≤2^k*A)
    (ha : 2^(2*k+1)*D*U*z≤2*H)
    (hb : A*H≤B*D*U^2) : 2^k*z≤U := by
  rw [Nat.pow_succ, show 2*k=k+k by omega, Nat.pow_add] at ha
  have := Nat.mul_le_mul_left A ha
  have := Nat.mul_le_mul_right (D*U^2) he
  apply Nat.le_of_mul_le_mul_left _
    (show 0<2*2^k*D*U*A from Nat.mul_pos
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) hD) hU) hA)
  grind

theorem bounded (f : Weight d) : ∃ b, ∀ x, f x≤b := by
  induction d with
  | zero => exact ⟨f (),fun _ => Nat.le_refl _⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih (face f none)
    obtain ⟨b,hb⟩ := ih (face f (some 0))
    obtain ⟨c,hc⟩ := ih (face f (some 1))
    obtain ⟨e,he⟩ := ih (face f (some 2))
    refine ⟨a+b+c+e,?_⟩
    rintro ⟨s,x⟩
    have := ha x
    have := hb x
    have := hc x
    have := he x
    unfold face at *
    cases s with
    | none => omega
    | some j =>
      rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> omega

/-- If the dimension is at most k a², at most a 2^(-k) fraction
of the mass is farther than 2a(k+1) from its weighted mean. -/
theorem concentration (hU : Product U) (hM : 0<mass U) (hf : Lip f)
    (ha : 0<a) (hd : d≤a^2*k) :
    2^k*acc U (tail (2*a*(k+1)) U f) ≤ mass U := by
  obtain ⟨b,hb⟩ := bounded f
  rw [show 2*a*(k+1)=a*(2*k+1+1) by grind]
  exact finish (show 0<norm a b from Nat.pow_pos (Nat.mul_pos ha (by omega)))
    hM (Nat.pow_pos (Nat.mul_pos (by decide) (Nat.pow_pos ha))) (spend ha hd)
    (aggregate ha (2*k+1) U hb) (moments a b hU hf hb)
end

end Ternary.Sanderling
