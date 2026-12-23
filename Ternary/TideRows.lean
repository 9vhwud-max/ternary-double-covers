import Ternary.TideScale

/-! A bound of nine averaged over each occurrence's own singleton
coordinates suffices. All estimates include repeated occurrences. -/
namespace Ternary.Tide
open Lower Chart DawnMix SupportCode Active Active.Refine Active.Refine.Foot
open Active.Refine.Foot.Offset Active.Refine.Foot.Offset.Carrier
open Beacon CometInd NovaDistance Quartz
set_option maxHeartbeats 3200000
variable {d : Nat} {A M : List (Box d)} {x : Window d} {b c : Box d}

def BalancedRows (A : List (Box d)) :=
  ∀ b ∈ A, total A (shared b) ≤ 9*flanks b

theorem mean (A : List (Box d)) (b : Box d) :
    total A (shared b) =
      sumI (fun i => unit (axis b i)*total A (fun c => unit (axis c i))) := by
  unfold shared
  simp only [←total_scale]
  rw [sumI_swap]

theorem localNine (p : ∀ i, total A (fun b => unit (axis b i)) ≤ 9) : BalancedRows A := by
  intro b _
  rw [mean,flanks,←sumI_mul]
  apply sumI_mono;intro i
  rw [Nat.mul_comm 9];exact Nat.mul_le_mul_left _ (p i)

theorem self (b : Box d) : edge b b + 2^d*bonus b=2^d := by
  have e : span b b=0 := by
    have q (s : Side) : diff s s=0 := by cases s <;> simp [diff]
    simp [span,q,sumI_zero]
  have h (x : Window d) : oddHit x b * oddHit x b=oddHit x b := by
    rcases (show oddHit x b=0 ∨ oddHit x b=1 by unfold oddHit;omega) with y|y <;> simp [y]
  have t := marks [b]
  simpa [edge,e,joint,h,count] using t

theorem row (p : BalancedRows A) (g : b ∈ A) :
    total A (edge b) + 9*2^d*bonus b ≤ 9*2^d := by
  by_cases nz : 0 < flanks b
  · have z : bonus b=0 := by
      by_cases y : bonus b=1
      · have t (i) : unit (axis b i)=0 := by
          obtain ⟨v,q⟩ := (Quartz.complete _).mp y i
          rw [q];exact (by decide : ∀ j, unit (.omitOne j)=0) v
        simp [flanks,t,sumI_zero] at nz
      unfold bonus at *;split at y <;> simp_all
    rw [z,Nat.mul_zero,Nat.add_zero]
    have e := total_le A (fun c => flanks b*edge b c) (fun c => 2^d * shared b c)
      (fun c _ => charge b c)
    rw [total_scale,total_scale] at e
    have q := Nat.mul_le_mul_left (2^d) (p _ g)
    apply Nat.le_of_mul_le_mul_left _ nz
    exact Nat.le_trans (Nat.le_trans e q) (Nat.le_of_eq (by ac_rfl))
  have u (c : Box d) : edge b c=0 := by
    have := distances b c
    rw [edge,noneShared (by omega),Nat.zero_mul]
  have y := self b
  rw [u,Nat.zero_add] at y
  rw [show edge b=(fun _ => 0) from funext u,total_const,Nat.zero_mul,Nat.zero_add,Nat.mul_assoc,y]
  exact Nat.le_refl _

theorem doubleCount (A : List (Box d)) :
    total A (fun b => total A (edge b)) = 2*energy A+total A (fun b => edge b b) := by
  unfold energy
  induction A with
  | nil => rfl
  | cons b A ih =>
    rw [total_cons,total_cons]
    simp only [total_cons,total_plus,duos,ih,show (fun c => edge c b)=edge b by
      funext c;exact symmetric c b]
    omega

theorem estimate (p : BalancedRows A) :
    energy A+4*(2^d*total A bonus) ≤ 4*(2^d*A.length) := by
  have t := total_le A (fun b => total A (edge b)+9*2^d*bonus b)
    (fun _ => 9*2^d) (fun _ m => row p m)
  have e := congrArg (total A) (funext (fun b : Box d => self b))
  rw [total_plus,total_scale,total_const] at e
  rw [total_plus,total_scale,total_const,doubleCount,Nat.mul_assoc,Nat.mul_assoc] at t
  omega

end Ternary.Tide
