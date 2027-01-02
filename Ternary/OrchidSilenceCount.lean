import Ternary.OleariaBonusNoUniversal

/-! Half the selections contain a specified test. -/
namespace Ternary.OrchidSilence
open Cycle Lift
set_option maxHeartbeats 21680000
set_option maxRecDepth 21686

open Lower Chart
open NemesiaColumn NemesiaTrace NerineEvent NerineRegion NerineBudget
open NerineRail NerineTwo NerineWide OleariaFace OleariaShare OleariaScope
variable {α : Type} {X Y Z U V W : List α} {x y z : α}
variable {p q s t : α → Bool} {P : List (α → Bool)}
variable {C : List (Col α)} {c A B : Col α} {d k n : Nat}
variable {i j a b e f : Fin 3}
noncomputable def marked (p : α → Bool) (S : List (α → Bool)) : Nat :=
  open Classical in if p∈S then 1 else 0

theorem count (a : p∈P) : 2^P.length≤2*face P (marked p) := by
  induction P with
  | nil => simp at a
  | cons q P ih =>
    rw [recurse,List.length_cons,Nat.pow_succ]
    rcases List.mem_cons.mp a with rfl | h
    · have t : (fun S => marked p (p::S))=(fun _ => 1) := by
        funext S
        simp [marked]
      rw [t,OleariaCube.constant,Nat.mul_one]
      omega
    have g : face P (marked p)≤face P (fun S => marked p (q::S)) := by
      apply OleariaFace.compare
      intro S _
      unfold marked
      split
      · rename_i b
        rw [ite_eq_left (List.mem_cons_of_mem _ b)]
        exact Nat.le_refl _
      exact Nat.zero_le _
    specialize ih h
    omega

end Ternary.OrchidSilence
