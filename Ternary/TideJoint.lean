import Ternary.TideFlow

/-! Counting common marks on odd windows. A common singleton of
the same letter makes the two parity classes exactly equal. -/
namespace Ternary.Tide
open Lower Chart DawnMix SupportCode Active Active.Refine Active.Refine.Foot
open Active.Refine.Foot.Offset Active.Refine.Foot.Offset.Carrier
open Beacon CometInd NovaDistance Quartz
set_option maxHeartbeats 3200000
variable {d : Nat} {A M : List (Box d)} {x : Window d} {b c : Box d}

def joint (b c : Box d) :=
  census 1 1 fun x => dark x*(oddHit x b * oddHit x c)

def unit (s : Side) := overlap none s % 2

def flanks (b : Box d) := sumI fun i => unit (axis b i)
def shared (b c : Box d) := sumI fun i => unit (axis b i)*unit (axis c i)
def agreement (b c : Box d) :=
  sumI fun i => if axis b i=axis c i then unit (axis b i) else 0

private theorem tail (b : Box (d+1)) (u : Cut) (x : Window d) :
    oddHit (d:=d+1) (u,x) b = (overlap u b.1%2) * oddHit x b.2 := by
  change overlap u b.1 * vol x b.2 % 2 = _
  rw [Nat.mul_mod]
  unfold oddHit
  rcases (show overlap u b.1%2=0 ∨ overlap u b.1%2=1 by omega) with q|q <;> simp [q]

theorem step (b c : Box (d+1)) :
    let a := unit b.1*unit c.1
    joint b c + 2*a*joint b.2 c.2 =
      2*a*jointSize b.2 c.2 + overlapSize b.1 c.1*joint b.2 c.2 := by
  have p (x : Window d) (u : Cut) :
      oddHit (d:=d+1) (u,x) b * oddHit (d:=d+1) (u,x) c =
        ((overlap u b.1%2)*(overlap u c.1%2)) * (oddHit x b.2*oddHit x c.2) := by
    rw [tail,tail c];ac_rfl
  dsimp only [joint,jointSize,unit]
  rw [census,←census_mul,←census_mul,←census_mul,←census_add,←census_add]
  apply congrArg (census 1 1)
  funext x
  have star : dark (d:=d+1) (none,x)=test x := by
    have a := sum x;have q := sum (d:=d+1) (none,x)
    rw [flip,ite_eq_left rfl] at q;omega
  have fixed (v) : dark (d:=d+1) (some v,x)=dark x := by
    change 2-test (d:=d+1) (some v,x)=dark x
    rw [flip];rfl
  simp only [p,star,fixed,overlapSize,sum4,sum3,Nat.one_mul]
  have := sum x
  grind

theorem twice (b c : Box d) : joint b c ≤ 2*jointSize b c := by
  unfold joint jointSize
  rw [←census_mul]
  apply census_mono;intro x
  exact Nat.mul_le_mul_right _ (by have := sum x;omega)

theorem noneShared (h : shared b c=0) : joint b c=0 := by
  induction d with
  | zero => rfl
  | succ n ih =>
    change unit b.1 * unit c.1 + shared b.2 c.2=0 at h
    have t := step b c
    dsimp only at t
    rw [ih (b:=b.2) (c:=c.2) (by omega),show unit b.1*unit c.1=0 by omega] at t
    simpa using t

theorem equalClasses (h : 0<agreement b c) : joint b c=jointSize b c := by
  induction d with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    change 0 < (if b.1=c.1 then unit b.1 else 0) + agreement b.2 c.2 at h
    have t := step b c
    dsimp only at t
    rw [Beacon.together]
    by_cases v : 0<agreement b.2 c.2
    · rw [ih v] at t;omega
    have k : unit b.1*unit c.1=1 ∧ overlapSize b.1 c.1=2 :=
      (by
        intro s u
        cases s <;> cases u <;> rename_i a j <;> revert a j <;> decide :
        ∀ s u, 0<(if s=u then unit s else 0) → unit s * unit u=1 ∧ overlapSize s u=2)
          _ _ (by omega)
    rw [k.1,k.2] at t;rw [k.2];omega

end Ternary.Tide
