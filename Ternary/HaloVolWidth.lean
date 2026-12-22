import Ternary.HaloVol
import Ternary.Flare

/-!
A two-point tangent for the exact volume identity. All widths are in
the full ambient dimension. There is no requirement on the prefix.
-/
namespace Ternary.HaloWidth
open Lower Chart DawnMix EmberPattern FlarePick BeaconCut GaleTie
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 400
variable {d : Nat} {A M : List (Box (d+3))}

private theorem account (L : List (Box (d+3))) :
    massTail L + 6*L.length = (d+3)*L.length + total L pairs + alpha L := by
  have step {n : Nat} (b : Box (n+1)) : pairs b + (2-size b.1) = pairs b.2 + 1 := by
    have e : size b.1 = 1 + isPair b.1 := side_mass b.1
    rw [pairs,e];cases b.1 <;> simp [isPair]
  unfold massTail alpha
  induction L with
  | nil => simp
  | cons b L ih =>
    simp only [total_cons,List.length_cons,Nat.mul_succ,singles,first,second,third,tail] at ih ⊢
    have := step b;have := step b.2;have := step b.2.2;omega

theorem faceBudget (lo : Floor (d+2)) (h : Mixed A M) :
    3*(d+3)*2^(d+2) ≤ (d+3)*(A.length+M.length) + total A pairs + total M pairs := by
  have := account A;have := account M
  have t := axisBudget lo h;have := FlareAtom.alphaBudget lo h
  rw [Nat.pow_add] at t ⊢
  grind

def loss (k p : Nat) := (k-(p+1)) + (p-(k+1))

def penalty {n : Nat} (L : List (Box n)) (k a : Nat) :=
  total L (fun b => loss k (pairs b + a))

def reserve {n : Nat} (A M : List (Box n)) (k : Nat) :=
  M.length + penalty A k 0 + penalty M k 1

private theorem two (u : Nat) : 1 + u + (u-1) ≤ 2^u := by
  induction u with
  | zero => decide
  | succ u ih =>
    rw [Nat.pow_succ]
    by_cases e : u = 0
    · subst u;decide
    omega

theorem tangent (k p : Nat) :
    2^k * (1+p+loss k p) ≤ 2^k*k + 2^p := by
  rcases Nat.lt_or_ge p k with le|ge
  · rw [show 1+p+loss k p = k by unfold loss;omega]
    exact Nat.le_add_right _ _
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ge
  rw [show 1+(k+u)+loss k (k+u) = k + (1+u+(u-1)) by unfold loss;omega,
      Nat.mul_add,Nat.pow_add]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (two u)) _

private theorem listTangent {n : Nat} (L : List (Box n)) (k a : Nat) :
    2^k * ((1+a)*L.length + total L pairs + penalty L k a) ≤
    2^k*k*L.length + 2^a*total L (vol (top n)) := by
  induction L with
  | nil => simp [penalty]
  | cons b L ih =>
    have t := tangent k (pairs b + a)
    rw [Nat.pow_add] at t
    unfold penalty at *
    simp only [List.length_cons,total_cons,top_vol,Nat.mul_succ,Nat.mul_add] at *
    grind

private theorem full (n : Nat) : mass (top n) (fun _ => 2) = 2*3^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [top,mass,ih,Nat.pow_succ];omega

/-- A full-dimensional estimate with a free choice of integer tangent. -/
theorem width (lo : Floor (d+2)) (h : Mixed A M) (k : Nat) :
    2^k * (3*(d+3)*2^(d+2) + (A.length+M.length) + reserve A M k) ≤
    2^k * (d+3+k) * (A.length+M.length) + 2*3^(d+3) := by
  have e : total A (vol (top (d+3))) + 2*total M (vol (top (d+3))) = 2*3^(d+3) := by
    rw [←mass_tally,←mass_tally,←mass_mul,←mass_add,funext h,full]
  have := Nat.mul_le_mul_left (2^k) (faceBudget lo h)
  have := listTangent A k 0;have := listTangent M k 1
  unfold reserve
  grind

def pivot (n : Nat) := (117*n+199)/200

private theorem exponential (n : Nat) : 3^n ≤ 2^(pivot n)*2^n := by
  apply (Nat.pow_le_pow_iff_left (show (200:Nat) ≠ 0 by decide)).mp
  have h := Nat.pow_le_pow_left (show (3:Nat)^200 ≤ 2^317 by decide) n
  rw [←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm 200] at h
  rw [←Nat.pow_add,←Nat.pow_mul,←Nat.pow_mul]
  exact Nat.le_trans h (Nat.pow_le_pow_right (by decide) (by unfold pivot;omega))

private theorem algebra (D t n k r : Nat) (hk : 200*k ≤ 117*D+199)
    (w : 3*D*t + n + r ≤ (D+k)*n + 2*(2*t)) :
    300*D*(2*t) + 200*r + n ≤ 317*D*n + 400*(2*t) := by
  have := Nat.mul_le_mul_right n hk
  grind

/-- No common pair condition and no assumption on low windows. -/
theorem universal (lo : Floor (d+2)) (h : Mixed A M) :
    300*(d+3)*2^(d+3) + 200*reserve A M (pivot (d+3)) + (A.length+M.length) ≤
      317*(d+3)*(A.length+M.length) + 400*2^(d+3) := by
  let k := pivot (d+3)
  have e := exponential (d+3)
  have t := width lo h k
  have s : 3*(d+3)*2^(d+2) + (A.length+M.length) + reserve A M k ≤
      (d+3+k)*(A.length+M.length) + 2*2^(d+3) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos k)
    unfold k at *
    grind
  rw [Nat.pow_succ 2 (d+2),Nat.mul_comm (2^(d+2)) 2] at s ⊢
  exact algebra (d+3) _ _ _ _ (by unfold k pivot;omega) s

theorem sufficient (lo : Floor (d+2)) (h : Mixed A M)
    (paid : (17*(d+3)+399)*2^(d+3) ≤ 200*reserve A M (pivot (d+3))) :
    2^(d+3) ≤ A.length + M.length := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 317*(d+3)-1 by omega)
  have := universal lo h
  have eq (a : Nat) : (317*(d+3)-1)*a + a = 317*(d+3)*a := by
    rw [←Nat.succ_mul,show (317*(d+3)-1).succ = 317*(d+3) by omega]
  have := eq (2^(d+3));have := eq (A.length+M.length)
  grind

theorem large (lo : Floor (d+2)) (h : Mixed A M) (big : 3400 ≤ d+3) :
    473 * 2^(d+3) ≤ 500 * (A.length + M.length) := by
  have := universal lo h
  have := Nat.mul_le_mul_right (2^(d+3)) big
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 317*(d+3) by omega)
  grind

end Ternary.HaloWidth
