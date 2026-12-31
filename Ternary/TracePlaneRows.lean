import Ternary.TraceJoinFace

/-! Incidences of points with a selected list of boxes. -/
namespace Ternary.TracePlane
open Cycle Lift
set_option maxHeartbeats 10700000
set_option maxRecDepth 10706

open TraceLine (Pt Hit Even here there)
open TraceList (Null Total Free Linear)
variable {n : Nat} {x y : Pt n} {a b : Fin 3} {t : Fin n}
variable {B D : List (Pt n)} {F : Pt n → Bool}
variable {ι : Type} {w : ι → Pt n} {i j k r : ι} {L C : List ι}
open TraceBand (Thin Twice Inside)
open TraceFace (color Sealed)
open TraceDefect (All)
open TraceEven (Anchor)
open TraceCount (sealedList correction)
open TraceSlot (owners)
variable {κ : Type} {v : κ → Pt n} {M : List κ} {Y Z : List (Pt n)}
open Classical in
noncomputable def row (x : Pt n) (Y : List (Pt n)) :=
  Y.filter fun y => decide (Hit x y)

theorem mem : y∈row x Y ↔ y∈Y ∧ Hit x y := by
  simp [row]

noncomputable def cost (w : ι → Pt n) (L : List ι) (Y : List (Pt n)) :=
  (L.map fun i => (row (w i) Y).length).sum

theorem empty (w : ι → Pt n) (L : List ι) : cost w L []=0 := by
  induction L with
  | nil => rfl
  | cons i L ih => exact (Nat.zero_add _).trans ih

theorem join (w : ι → Pt n) (i : ι) (L : List ι) (Y : List (Pt n)) :
    cost w (i::L) Y=(row (w i) Y).length+cost w L Y := rfl

end Ternary.TracePlane
