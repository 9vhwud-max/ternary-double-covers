import Ternary.BrushfinchPullback

/-! Transport arbitrary coordinates to the front and return masks to their original positions. -/
namespace Ternary.Brushfinch
open Lower Chart
set_option maxHeartbeats 4920000
set_option maxRecDepth 4926

open scoped Classical
open Chart.Step CometInd Coucal Ploverling
variable {d k : Nat} {a b c : Box d} {A B C L M : List (Box d)}
variable {s t u : Side} {v : Fin 3} {G : List (Box (d+1))}
open Duskywing
open Nightowl
variable {x y : Option (Fin 3)}
open Gouldian Active
open Parrotfinch
open Jackalhawk
open Crestedhawk
open Yellowcrown
variable {i : Fin (d+1)} {l m n r : Box (d+1)}

open Tuftbill
variable {w : Side} {f : Box d}
open Leaflove
open Halfcollar
open Rivertern
open Blackbun
open Yellowfront
open Oriolefinch
open Woodshrike
variable {j o : Fin 3} {N : List (Box d)}
open Malimbe
variable {D : Nat} {F : Box d → Box D}

/-- Take one slot to the front and keep the order of all other slots. -/
def raiseAt (i : Fin (d+1)) (l : Box (d+1)) : Box (d+1) := (axis l i,shrink l i)

def undoAt (i : Fin (d+1)) (l : Box (d+1)) : Box (d+1) := extendAt l.2 i l.1

theorem bring (l : Box (d+1)) (i : Fin (d+1)) (v : Fin 3) (p : Point d) :
    hit l (extendAt p i v)=hit (raiseAt i l) (v,p) :=
  Roughleg.extension_hit l p i v

theorem raise_pull (G : List (Box (d+1))) (i : Fin (d+1)) : Pullback G (raiseAt i) := by
  intro Y
  refine ⟨Y.map (undoAt i),by simp,?_⟩
  intro q
  obtain ⟨p,j,rfl⟩ := peel i q
  refine .inr ⟨(j,p),?_,fun l _ => bring l i j p⟩
  apply Eq.symm
  apply mapped
  intro b _
  exact (together b.2 p i b.1 j).symm

theorem raise_twice (h : CometCore.Twice G) (i : Fin (d+1)) :
    CometCore.Twice (G.map (raiseAt i)) := by
  rintro ⟨v,p⟩
  have r := mapped G (raiseAt i) (extendAt p i v) (v,p) (fun b _ => bring b i v p)
  have t := h (extendAt p i v)
  rwa [r] at t

end Ternary.Brushfinch
