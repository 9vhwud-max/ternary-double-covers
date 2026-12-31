import Ternary.TraceOracleCap

/-! Keep the entire unused part of the incidence bound. -/
namespace Ternary.TraceOracle
open Cycle Lift
set_option maxHeartbeats 10710000
set_option maxRecDepth 10716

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
open TracePlane (row cost)
noncomputable def refund (w : ι → Pt n) (L : List ι) (Y : List (Pt n)) :=
  (Y.map fun y => 2-(owners w L y).length).sum

theorem bill (d : Thin w) (t : L.Nodup) (Y : List (Pt n)) :
    cost w L Y+refund w L Y=2*Y.length := by
  induction Y with
  | nil => simpa [refund] using TracePlane.empty w L
  | cons x Y ih =>
    have m := cap d t x
    rw [TracePlane.add,List.length_cons,Nat.mul_succ]
    change _ + (2-(owners w L x).length + refund w L Y)=_
    omega

end Ternary.TraceOracle
