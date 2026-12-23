import Ternary.TideJoint

/-! A directed charge comparing an odd-window intersection to the
fraction of singleton positions shared by the other occurrence. -/
namespace Ternary.Tide
open Lower Chart DawnMix SupportCode Active Active.Refine Active.Refine.Foot
open Active.Refine.Foot.Offset Active.Refine.Foot.Offset.Carrier
open Beacon CometInd NovaDistance Quartz
set_option maxHeartbeats 3200000
variable {d : Nat} {A M : List (Box d)} {x : Window d} {b c : Box d}

def edge (b c : Box d) := joint b c * 2^span b c
def energy (A : List (Box d)) := duos A edge

theorem distances (b c : Box d) :
    span b c + flanks b ≤ dist b c + agreement b c ∧ agreement b c ≤ shared b c ∧
      shared b c ≤ flanks b := by
  have t (s v : Side) :
      diff s v + unit s ≤ (if s=v then 0 else 1) + (if s=v then unit s else 0) ∧
      (if s=v then unit s else 0) ≤ unit s*unit v ∧ unit s*unit v ≤ unit s := by
    cases s <;> cases v <;> rename_i a j <;> revert a j <;> decide
  unfold span flanks dist agreement shared
  rw [←sumI_add,←sumI_add]
  exact ⟨sumI_mono (fun i => (t _ _).1),sumI_mono (fun i => (t _ _).2.1),
     sumI_mono (fun i => (t _ _).2.2)⟩

theorem scale (b c : Box d) :
    2^(flanks b-agreement b c)*(jointSize b c*2^span b c) ≤ 2^d := by
  have t := distances b c
  have a := Nat.pow_le_pow_right (by decide : 0<2)
     (show flanks b-agreement b c + span b c ≤ dist b c by omega)
  have u := Nat.le_trans (Nat.mul_le_mul_right (jointSize b c) a) (pairDiscount b c)
  rw [Nat.pow_add] at u
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) u

private theorem geometric (m k u : Nat) (a : k ≤ u) (z : 0 < u) :
    m ≤ u*2^(m-k) := by
  by_cases e : k < m
  · have x := Nat.mul_le_mul_right (m-k) (show 1≤u by omega)
    have y := Nat.mul_le_mul_left u (show 1≤m-k by omega)
    have t := Nat.mul_le_mul_left u (Quartz.tangent 0 (m-k))
    rw [Nat.mul_zero,Nat.zero_add (2^(m-k)),←Nat.mul_assoc,Nat.mul_comm u 2,Nat.mul_assoc] at t
    omega
  rw [Nat.sub_eq_zero_of_le (by omega),Nat.pow_zero,Nat.mul_one];omega

theorem charge (b c : Box d) : flanks b * edge b c ≤ 2^d * shared b c := by
  by_cases n : shared b c=0
  · simp [edge,noneShared n]
  have t := distances b c
  have k := scale b c
  by_cases e : 0<agreement b c
  · have a := Nat.mul_le_mul_right (jointSize b c*2^span b c)
      (geometric (flanks b) (agreement b c) (shared b c) t.2.1 (by omega))
    rw [Nat.mul_assoc] at a
    rw [edge,equalClasses e,Nat.mul_comm (2^d)]
    exact Nat.le_trans a (Nat.mul_le_mul_left _ k)
  rw [show agreement b c=0 by omega,Nat.sub_zero] at k
  have l := Nat.mul_le_mul_right (jointSize b c*2^span b c) (Quartz.tangent 0 (flanks b))
  rw [show 2^(0+1)=2 by rfl,Nat.mul_zero,Nat.zero_add,Nat.mul_assoc] at l
  have r := Nat.mul_le_mul_left (flanks b) (Nat.mul_le_mul_right (2^span b c) (twice b c))
  rw [Nat.mul_assoc 2,Nat.mul_left_comm (flanks b) 2] at r
  have v := Nat.mul_le_mul_left (2^d) (show 1≤shared b c by omega)
  unfold edge;omega

theorem symmetric (b c : Box d) : edge b c = edge c b := by
  have h : span b c=span c b := by
    apply congrArg sumI;funext i
    have e (s t : Side) : diff s t=diff t s := by
      cases s <;> cases t <;> rename_i a j <;> revert a j <;> decide
    exact e _ _
  have a : joint b c=joint c b := by
    apply congrArg (census 1 1);funext x
    rw [Nat.mul_comm (oddHit x b)]
  rw [edge,edge,h,a]

end Ternary.Tide
