import Ternary.GroveRootRight

/-! Elementary control of injective lists of images. -/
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
theorem inject (f : α → β) {U : List α} (h : U.Nodup)
    (e : ∀ x y, f x=f y → x=y) : (U.map f).Nodup :=
  List.Pairwise.map f (fun x y n k => n (e x y k)) h

theorem unique {f : α → β} {U : List α} (h : (U.map f).Nodup)
    {x y : α} (a : x∈U) (b : y∈U) (e : f x=f y) : x=y := by
  induction U with
  | nil => simp at a
  | cons u U ih =>
    rw [List.map_cons,List.nodup_cons] at h
    rcases List.mem_cons.mp a with rfl|ha
    · rcases List.mem_cons.mp b with rfl|hb
      · rfl
      exact False.elim (h.1 (List.mem_map.mpr ⟨y,hb,e.symm⟩))
    rcases List.mem_cons.mp b with rfl|hb
    · exact False.elim (h.1 (List.mem_map.mpr ⟨x,ha,e⟩))
    exact ih h.2 ha hb

end Ternary.GroveSpine
