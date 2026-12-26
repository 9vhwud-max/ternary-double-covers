import Ternary.GreylagHeads

/-! Remove the head-width restriction and recover one unit per block. -/
namespace Ternary.Greylag
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar
variable {j d : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}

variable {V : List (Block j d)} {P : List (Box (d+j))}

theorem same_bit (h : Twice L) (c : Window j) :
    bit L c = CometCore.load L c := by
  unfold bit CometCore.load
  rw [←mass_inner h c]
  omega

theorem heads_left (v : Valid V) (w : Window d) (c : Window j) :
    total (heads V w) (fun C => bit C c) = left V w c := by
  unfold left
  induction V with
  | nil => rfl
  | cons a V ih =>
    have ht := ih (fun b hb => v b (by simp [hb]))
    have hp := (v a List.mem_cons_self).2.1
    rw [heads_cons,total_cons,total_cons,ht]
    rcases mark_choice w a.2 with e|e
    · rw [e,ite_eq_right (by decide : (0:Nat)≠1),Nat.zero_mul]
      simp [bit]
    · rw [e,ite_eq_left rfl,Nat.one_mul,same_bit hp]

theorem selected_right (P : List (Box (d+j))) (w : Window d) (c : Window j) :
    total (selected j P w) (mark c) = right P w c := by
  unfold selected right
  induction P with
  | nil => rfl
  | cons b P ih =>
    rw [total_cons]
    rcases mark_choice w (separate d j b).2 with e|e <;> simp [e,ih]

theorem window_floor (v : Valid V) (h : DawnMix.Mixed (stack V) P)
    (w : Window d) :
    2^j+active V w ≤ costAt V P w := by
  have ht : Test (heads V w) (selected j P w) 0 := by
    intro c _
    rw [heads_left v,selected_right]
    exact odd_cover v h w c
  have hx := full_test (heads_regular v w) ht
  rw [heads_groups v,size,heads_cost,selected_cost] at hx
  exact hx

/-- A full unit for each block, at every width and tail dimension. -/
theorem blocks (v : Valid V) (h : DawnMix.Mixed (stack V) P) :
    2^(d+j)+V.length ≤ (stack V).length+P.length := by
  have hx := census_mono 1 1 (f:=fun w => 2^j+active V w)
    (g:=costAt V P) (window_floor v h)
  rw [census_add,base_cost,active_total,total_costAt,←Nat.mul_add] at hx
  exact Nat.le_of_mul_le_mul_left hx (Nat.pow_pos (by decide))

theorem common {B : List (Box (d+j))} (hu : Uniform j d B)
    (h : DawnMix.Mixed B P) :
    2^(d+j)+live B ≤ B.length+P.length := by
  obtain ⟨V,v,hq,he⟩ := grouping hu (mixed_even h)
  have ht : DawnMix.Mixed (stack V) P := by
    intro x; rw [he]; exact h x
  have hx := blocks v ht
  rw [hq] at hx
  cases V with
  | nil => simp [stack] at hq; simp [live,←hq] at *; omega
  | cons a V =>
    rw [List.length_cons] at hx
    unfold live; split <;> omega

end Ternary.Greylag
