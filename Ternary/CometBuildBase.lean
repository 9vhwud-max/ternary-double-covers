import Ternary.Bounds

/-! Cycle schedules with an arbitrary residual doubled partition.
    The second argument tracks excess *over* two to the dimension. -/
namespace Ternary.CometBuild
open Cycle
set_option maxHeartbeats 2000000

inductive Schedule : Nat → Nat → Prop where
  | start (r : Nat) : Schedule r (2^r)
  | step {r e} (j : Nat) : 0 < j → Schedule r e →
      Schedule (r+j) (2^r + (masks j).length*e)

theorem Schedule.sound {d e} (h : Schedule d e) : Realized d (2^d + e) := by
  induction h with
  | start r => simpa only [Nat.two_mul] using trivial_cover r
  | @step r e j jp h ih =>
    have a := len_masks j jp
    have b := congrArg (fun z => z * 2^r) a
    rw [Nat.pow_add]
    rw [show 2^r * 2^j + (2^r + (masks j).length*e) =
      2*j*2^r + (masks j).length*(2^r+e) by grind]
    exact ih.step j

theorem Schedule.pad {d e} (h : Schedule d e) (r : Nat) :
    Schedule (r+d) (2^r * e) := by
  induction h with
  | start d => rw [←Nat.pow_add];exact .start _
  | @step d e j jp _ ih =>
    have t := ih.step j jp
    rw [Nat.add_assoc, Nat.pow_add] at t
    rw [Nat.mul_add,Nat.mul_left_comm _ (masks j).length]
    exact t

def seed : List Nat → Nat × Nat
  | [] => (0,1)
  | j :: l => let (d,e) := seed l
              (d+j+1,2^d+(2^(j+1)+1-2*(j+1))*e)

theorem seeded (l : List Nat) : Schedule (seed l).1 (seed l).2 := by
  induction l with
  | nil => exact .start 0
  | cons j l ih =>
    have a := len_masks (j+1) (by omega)
    have t := ih.step (j+1) (by omega)
    rw [show (masks (j+1)).length = 2^(j+1)+1-2*(j+1) by omega,←Nat.add_assoc] at t
    simpa [seed] using t

def initial : Nat → List Nat
  | 2 => [1,1]
  | 3 => [2,2,1]
  | 4 => [3,3,2,2,1]
  | 5 => [4,4,4,3,3,3,2,1]
  | _ => [5,5,5,5,5,4,4,4,3,3,3,2,1,1]

theorem small {k : Nat} (lo : 2 ≤ k) (hi : k ≤ 6) :
    ∃ e, Schedule (2^k) e ∧ (2*k-3)*e ≤ 2^(2^k) := by
  have t := seeded (initial k)
  have a : (seed (initial k)).1 = 2^k ∧
      (2*k-3)*(seed (initial k)).2 ≤ 2^(2^k) := by
    rcases (show k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 by omega) with
      rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  rw [a.1] at t
  exact ⟨_,t,a.2⟩

theorem repeatStep {r e j a c : Nat} (h : Schedule r e) (jp : 0 < j)
    (hc : c=(masks j).length) (ha : a+c=2^j) (t : Nat) :
    ∃ y, Schedule (r+j*t) y ∧
      a*y + c^t*2^r = 2^r*(2^j)^t + a*c^t*e := by
  induction t with
  | zero => exact ⟨e,by simpa using h,by simp;omega⟩
  | succ t ih =>
    obtain ⟨y,b,u⟩ := ih
    rw [Nat.mul_succ,←Nat.add_assoc]
    refine ⟨_,b.step j jp,?_⟩
    rw [←hc,Nat.pow_add, Nat.pow_mul, Nat.pow_succ c, Nat.pow_succ (2^j)]
    have v := congrArg (fun z => c*z) u
    have w := congrArg (fun z => z*(2^r*(2^j)^t)) ha
    grind

end Ternary.CometBuild
