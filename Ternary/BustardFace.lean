import Ternary.BustardCorner

/-! Triggers retaining all omission colours give nonzero low bits. -/
namespace Ternary.Bustard
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow Nunbird
open Nighthawk
open Fruitcrow
variable {C : List (Box (d+3))} {P Q : List (Box d)}
  {a b : Fin 3} {x : Point d}

theorem retain {b : Box (d+1)} {v} (m : b∈L) (s : b.1.hit v=1) :
    b.2∈crop (some v) L := by
  induction L with
  | nil => cases m
  | cons a L ih =>
    rcases List.mem_cons.mp m with rfl|m
    · simp [crop,show_hit,s]
    rw [crop]
    split
    · exact List.mem_cons_of_mem _ (ih m)
    exact ih m

theorem survive {u : Box (d+3)} (p : Panel3 C) (m : u∈C)
    (y : u.1≠.omitOne a) (z : u.2.1≠.omitOne b) :
    u.2.2∈Face C a b := by
  have v : ∀ (s : Side) (a : Fin 3), zed s=0 → s≠.omitOne a → s.hit a=1 := by
    intro s;cases s <;> rename_i u <;> revert u <;> decide
  exact retain (retain m (v _ _ (p.1 u m) y))
    (v _ _ (p.2.1 _ (List.mem_map_of_mem m)) z)

theorem glow_face (p : Panel3 C) (h : Panel C) (t : Twice C)
    (k : ∀ v, ∃ z∈Face C a b, z.1=.omitOne v) : Glows (Row (Face C a b)) := by
  obtain ⟨u,m,y⟩ := k 0
  obtain ⟨w,n,z⟩ := k 1
  have v : moves (Face C a b) :=
    ⟨u,m,w,n,by rw [y,z];decide⟩
  have g : Panel (Face C a b) :=
    panel_sub (panel_sub h (crop_row _ _)) (crop_row _ _)
  have e := earn g (face_twice t _ _) (face_pair p _ _) v
  rw [star_pair (face_pair p _ _)] at e
  exact (detected (panel_sub g (fun _ m => m))).mp e

end Ternary.Bustard
