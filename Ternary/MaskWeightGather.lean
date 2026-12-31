import Ternary.MaskSplitSparse

/-! Sum over actual occurrences with repetition. -/
namespace Ternary.MaskWeight
open Cycle Lift
set_option maxHeartbeats 9000000
set_option maxRecDepth 9006

open Marshjay
open Larkjay (put same)
open Rustywing (Hue)
open Rainjay (alt away observe)
open Reedjay (sample)
open Snowjay (word form input)
open Waterjay (coord)
open MaskSource (mask)
open MaskPower (Wide)
variable {d : Nat}
def gather {α : Type} (L : List α) (f : α → Nat) := (L.map f).sum

variable {α β : Type}

theorem increase (L : List α) (f g : α → Nat) (h : ∀ x∈L, f x≤g x) :
    gather L f≤gather L g := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons a L ih =>
    exact Nat.add_le_add (h a (List.mem_cons_self)) (ih fun b q => h b (List.mem_cons_of_mem _ q))

theorem minor (L : List α) (f : α → Nat) {x : α} (m : x∈L) : f x≤gather L f := by
  obtain ⟨l,r,h⟩ := List.append_of_mem m
  simp only [h,gather,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
  omega

theorem add (L : List α) (f g : α → Nat) :
    gather L (fun a => f a+g a)=gather L f+gather L g := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    unfold gather at *
    simp only [List.map_cons,List.sum_cons,ih]
    omega

theorem mul (L : List α) (r : Nat) (f : α → Nat) :
    gather L (fun a => r*f a)=r*gather L f := by
  induction L with
  | nil => simp [gather]
  | cons a L ih =>
    unfold gather at *
    simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]

end Ternary.MaskWeight
