import Ternary.GreenbrowThin

/-! Two sources of strictness and the defect of each box. -/
namespace Ternary.Nightbird
open Cycle Lift
set_option maxHeartbeats 6580000
set_option maxRecDepth 6586

open Rustywing Amberwing Greenbrow
variable {d : Nat} {b : Tile} {L : List Tile}

def spot (d : Nat) (i : Hue) (b : Tile) : Nat :=
  if b = List.replicate d (.one i) then 1 else 0

def pureCost (d : Nat) (b : Tile) := tri (fun i => spot d i b)

def Special (b : Tile) : Prop := 0 < ones b 0 ∧ 0 < ones b 1 ∧ 0 < ones b 2

instance (b : Tile) : Decidable (Special b) := by unfold Special; infer_instance

def specialCost (b : Tile) : Nat := if Special b then 1 else 0

def loss (d : Nat) (b : Tile) := 2*faces b - (4+2^d*corners b)

theorem loss_zero (e : b.length=d) (u : Simple b) : loss d b = 0 := by
  subst d
  exact Nat.sub_eq_zero_of_le (simple_safe u)

theorem spot_le (i : Hue) (b : Tile) : spot d i b ≤ product (tip i) b := by
  unfold spot
  split
  · subst b
    simp [tip_constant,Side.hit]
  · exact Nat.zero_le _

theorem pure_le (d : Nat) (b : Tile) : pureCost d b ≤ corners b := by
  simp only [pureCost,corners,tri]
  exact Nat.add_le_add (Nat.add_le_add (spot_le 0 b) (spot_le 1 b)) (spot_le 2 b)

theorem all_colours (u : Special b) : faces b = 0 := by
  obtain ⟨i,j,k⟩ := u
  simp only [faces,tri,face,ite_eq_right (Nat.ne_of_gt i),
    ite_eq_right (Nat.ne_of_gt j),ite_eq_right (Nat.ne_of_gt k)]

theorem small_spot (h : 1 ≤ d) (a : Hue) :
    faces (List.replicate d (.one a)) ≤ 2 := by
  apply small_flat (a:=a)
  · intro s k
    have e : s = Side.one a := (List.mem_replicate.mp k).2
    subst s
    rfl
  apply List.count_pos_iff.mpr
  exact List.mem_replicate.mpr ⟨by omega,rfl⟩

theorem pure_small (h : 1 ≤ d) (u : 0 < pureCost d b) : faces b ≤ 2 := by
  simp only [pureCost,tri,spot] at u
  split at u
  · subst b; exact small_spot h 0
  split at u
  · subst b; exact small_spot h 1
  split at u
  · subst b; exact small_spot h 2
  omega

theorem local_bound (h : 1 ≤ d) (b : Tile) :
    2*faces b + 2^d*pureCost d b + 4*specialCost b ≤
      4 + 2^d*corners b + loss d b := by
  have k := Nat.mul_le_mul_left (2^d) (pure_le d b)
  unfold specialCost
  split
  · rename_i s
    rw [all_colours s]
    omega
  by_cases q : 0 < pureCost d b
  · have m := pure_small h q
    omega
  rw [show pureCost d b = 0 by omega,Nat.mul_zero]
  unfold loss
  omega

end Ternary.Nightbird
