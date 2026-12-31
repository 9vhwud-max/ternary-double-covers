import Ternary.GroveSpineImage

/-! Removing a prescribed list of distinct keys. -/
namespace Ternary.GroveSpine
open Cycle Lift
set_option maxHeartbeats 9420000
set_option maxRecDepth 9426

open Greyshrike (glue glue_hit)
open ForkBoard (Floor tensor prod)
open ForkCells (rect)
variable {α β γ δ : Type} {m n k r : Nat} {R P Q S : Floor}
open GroveSeed (Slice after)
open GroveRoot (left right tagL tagR)
theorem complement {U V : List α} (n : U.Nodup) (h : ∀ z∈U, z∈V) :
    ∃ W, (U++W).Perm V := by
  induction U generalizing V with
  | nil => exact ⟨V,List.Perm.refl _⟩
  | cons u U ih =>
    obtain ⟨A,B,e⟩ := List.append_of_mem (h u (by simp))
    subst V
    obtain ⟨d,g⟩ := List.nodup_cons.mp n
    have l : ∀ z∈U, z∈A++B := by
      intro z a
      have t := h z (List.mem_cons_of_mem _ a)
      have k : z≠u := by intro eq; exact d (eq ▸ a)
      simpa [k] using t
    obtain ⟨W,w⟩ := ih g l
    exact ⟨W,(w.cons u).trans List.perm_middle.symm⟩

theorem leftover {U : List P.Key} (n : U.Nodup) :
    ∃ W : List P.Key, W.Nodup ∧ U.length+W.length=P.keys.length ∧
      ∀ x∈U, x∉W := by
  obtain ⟨W,h⟩ := complement (V:=P.keys) n (fun z _ => P.all z)
  have s := h.nodup_iff.mpr (ForkBoard.distinct P)
  rw [List.nodup_append] at s
  refine ⟨W,s.2.1,by rw [←List.length_append,h.length_eq],?_⟩
  intro x m t
  exact s.2.2 x m x t rfl

end Ternary.GroveSpine
