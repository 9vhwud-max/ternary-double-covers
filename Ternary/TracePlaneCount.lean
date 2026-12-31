import Ternary.TracePlaneRows

/-! Row and column counts of the same incidences. -/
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
theorem add (w : ι → Pt n) (L : List ι) (x : Pt n) (Y : List (Pt n)) :
    cost w L (x::Y)=(owners w L x).length+cost w L Y := by
  classical
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [join,join w i L Y,ih]
    by_cases a : Hit (w i) x <;> simp [row,owners,a] <;> omega

theorem lower {b : Nat} (q : ∀ i∈L, b≤(row (w i) Y).length) :
    L.length*b≤cost w L Y := by
  induction L with
  | nil => simp [cost]
  | cons i L ih =>
    rw [join,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (q i (by simp)) (ih fun j m => q j (List.mem_cons_of_mem _ m))

end Ternary.TracePlane
