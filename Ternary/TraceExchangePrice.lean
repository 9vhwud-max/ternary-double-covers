import Ternary.TraceTwinRows

/-! A quadratic lower bound with the unspent incidence refund. -/
namespace Ternary.TraceExchange
open Cycle Lift
set_option maxHeartbeats 10730000
set_option maxRecDepth 10736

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
open TraceTwin (Joint)
open TraceOracle (refund)
noncomputable def units (w : ι → Pt n) (L : List ι) :=
  (sealedList w L).length-correction w L

noncomputable def need (w : ι → Pt n) (L : List ι) (v : κ → Pt n) (M : List κ)
    (Y : List (Pt n)) :=
  (sealedList w L).length * units v M + refund w (sealedList w L) Y

theorem one (d : Thin w) (h : All L) (e : Thin v) (k : All M)
    (q : Joint w v Y) : need w L v M Y ≤ 2*Y.length := by
  have b : (sealedList w L).length * units v M ≤ cost w (sealedList w L) Y := by
    apply TracePlane.lower
    exact fun _ m => TraceTwin.score e k q (TraceCount.has.mp m).2
  unfold need
  exact Nat.le_trans (Nat.add_le_add_right b _)
    (Nat.le_of_eq (TraceOracle.bill d (TraceOracle.nodup h w) Y))

end Ternary.TraceExchange
