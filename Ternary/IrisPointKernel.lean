import Ternary.HaloClipVariance
import Ternary.BeaconPrice

/-! A mixed second moment: one odd tail and one unrestricted tail trace. -/
namespace Ternary.IrisPoint
open Lower Chart DawnMix EmberPattern FlarePick GaleTie SupportCode Beacon
set_option maxHeartbeats 2200000
variable {d : Nat}

/-- Directions with a singleton on the left but a pair on the right. -/
def jump (s t : Side) := (1-isPair s)*isPair t
def ups : {d : Nat} → Box d → Box d → Nat
  | 0, _, _ => 0
  | _+1, b, c => jump b.1 c.1 + ups b.2 c.2

def contact (b c : Box d) := census 1 1 (fun x => oddHit x b * vol x c)
def kernel (s t : Side) := Active.sum4 fun u => overlap u s%2 * overlap u t

theorem product (b c : Box (d+1)) :
    contact b c = kernel b.1 c.1 * contact b.2 c.2 := by
  have m (x : Window d) (u : Cut) :
      oddHit (d:=d+1) (u,x) b = overlap u b.1%2 * oddHit x b.2 := by
    change overlap u b.1 * vol x b.2 % 2 = _
    rw [Nat.mul_mod]
    unfold oddHit
    rcases (show overlap u b.1%2=0 ∨ overlap u b.1%2=1 by omega) with q|q <;> simp [q]
  have p (x : Window d) (u : Cut) :
      oddHit (d:=d+1) (u,x) b * vol (d:=d+1) (u,x) c =
        (overlap u b.1%2 * overlap u c.1) * (oddHit x b.2 * vol x c.2) := by
    rw [m]
    change _ * (overlap u c.1 * vol x c.2) = _
    ac_rfl
  unfold contact
  rw [census,←census_mul]
  apply congrArg (census 1 1)
  funext x
  simp only [p,kernel,Active.sum4,sum3,Nat.one_mul,Nat.add_mul]

theorem amplify (b c : Box d) : 3^ups b c * jointSize b c ≤ contact b c := by
  induction d with
  | zero => exact Nat.le_refl 1
  | succ n ih =>
    have m (s t : Side) : 3^jump s t * overlapSize s t ≤ kernel s t := by
      cases s with
      | one a | omitOne a =>
        cases t with
        | one b | omitOne b => revert a b;decide
    rw [ups,Nat.pow_add,together,product]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul (m b.1 c.1) (ih b.2 c.2))

def radius (b c : Box d) := (ups b c + ups c b)/2
def factor (b c : Box d) := 3^radius b c

private theorem amgm (u v z : Nat) (p : z*z ≤ u*v) : 2*z ≤ u+v := by
  have q : 4*(u*v) ≤ (u+v)*(u+v) := by
    rcases Nat.le_total u v with h|h
    · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h;grind
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h;grind
  apply Nat.le_of_not_gt;intro h
  have := Nat.mul_self_lt_mul_self h
  have := Nat.mul_le_mul_left 4 p
  grind

theorem pairPrice (b c : Box d) {x y r s : Nat} (p : x*r=16) (q : y*s=16) :
    32 * (factor b c * jointSize b c) ≤ r*(y * contact b c) + s*(x * contact c b) := by
  have a : jointSize c b = jointSize b c := by
    apply congrArg (census 1 1);funext u;exact Nat.mul_comm _ _
  have t : 16*factor b c*(16*factor b c) ≤ r*(y*3^ups b c)*(s*(x*3^ups c b)) := by
    have t0 : factor b c * factor b c ≤ 3^ups b c * 3^ups c b := by
      rw [factor,←Nat.pow_add,←Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold radius; omega)
    calc
      _ = 16*16*(factor b c * factor b c) := by ac_rfl
      _ ≤ 16*16*(3^ups b c * 3^ups c b) := Nat.mul_le_mul_left _ t0
      _ = _ := by rw [show 16*16=x*r*(y*s) by rw [p,q]]; ac_rfl
  have t1 := Nat.mul_le_mul_right (jointSize b c) (amgm _ _ _ t)
  have left := Nat.mul_le_mul_left r (Nat.mul_le_mul_left y (amplify b c))
  have right := Nat.mul_le_mul_left s (Nat.mul_le_mul_left x (amplify c b))
  rw [a] at right
  grind

end Ternary.IrisPoint
