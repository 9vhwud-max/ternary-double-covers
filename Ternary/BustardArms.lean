import Ternary.BustardFace

/-! The two arms of a missing corner must meet in the suffix. -/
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

abbrev pivot (d : Nat) : Fin (d+3) := (0 : Fin (d+1)).succ.succ
abbrev second (d : Nat) : Fin (d+3) := (0 : Fin (d+2)).succ

theorem left_arm (p : Panel3 C) (h : Panel C) (t : Twice C) (z : avoids C a b)
    (u : broad C (pivot d) 0) {j : Fin 3} (k : j≠b) :
    Glows (Row (Face C a j)) := by
  apply glow_face p h t
  intro v
  obtain ⟨c,m,y,l⟩ := u v (.omitOne a)
  change c.1≠.omitOne a at l
  have w : c.2.1≠.omitOne j := by rw [(z c m).resolve_left l];exact fun e => k (Side.omitOne.inj e).symm
  exact ⟨_,survive p m l w,y⟩

theorem right_arm (p : Panel3 C) (h : Panel C) (t : Twice C) (z : avoids C a b)
    (u : broad C (pivot d) (second d)) {i : Fin 3} (k : i≠a) :
    Glows (Row (Face C i b)) := by
  apply glow_face p h t
  intro v
  obtain ⟨c,m,y,l⟩ := u v (.omitOne b)
  change c.2.1≠.omitOne b at l
  have w : c.1≠.omitOne i := by rw [(z c m).resolve_right l];exact fun e => k (Side.omitOne.inj e).symm
  exact ⟨_,survive p m w l,y⟩

theorem subface (C : List (Box (d+3))) (i j) :
    Row (Face C i j) ⊆ Row (Row (Row C)) := by
  intro x m
  obtain ⟨u,k,rfl⟩ := List.mem_map.mp m
  exact List.mem_map_of_mem (tail_subset _ (crop_row _ _ k))

theorem square_filled (p : Panel3 C) (h : Panel C) (t : Twice C)
    (u : broad C (pivot d) 0) (v : broad C (pivot d) (second d)) :
    ¬avoids C a b := by
  intro z
  have w : ∀ k : Fin 3, ∃ x, x≠k := by
    intro k;by_cases r : k=0
    · exact ⟨1,by omega⟩
    exact ⟨0,Ne.symm r⟩
  obtain ⟨i,ki⟩ := w a
  obtain ⟨j,kj⟩ := w b
  have s : Panel (Row (Row (Row C))) :=
    panel_sub (panel_sub (panel_sub h (fun _ m => m)) (fun _ m => m)) (fun _ m => m)
  obtain ⟨x,f,g⟩ := joint_point s (subface _ _ _) (subface _ _ _)
    (left_arm p h t z u kj) (right_arm p h t z v ki)
  exact incompatible p t z x i j f g

end Ternary.Bustard
