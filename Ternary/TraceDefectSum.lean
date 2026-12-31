import Ternary.TraceSplitParity

/-! Binary weights on an exhaustive repetition-free list of indices. -/
namespace Ternary.TraceDefect
open Cycle Lift
set_option maxHeartbeats 10270000
set_option maxRecDepth 10276

open TraceLine (Pt Hit Apart Even here there stay)
variable {ι : Type} {n : Nat} {x y : Pt n} {t : Fin n} {a b c : Fin 3}
variable {F G : Pt n → Bool}
variable {w : ι → Pt n} {i j k l : ι}
open TraceBand (Thin Twice Inside)
open TracePath (link)
variable {r : ι} {u v : ι → Bool} {L : List ι}
open TraceFace (color Solo Sealed)
open TraceSplit (cell)
noncomputable def value (w : ι → Pt n) (u : ι → Bool) :
    List ι → Pt n → Bool
  | [], _ => false
  | i::L, x => (u i && cell (w i) x) ^^ value w u L x

structure All (L : List ι) : Prop where
  unique : L.Nodup
  has : ∀ i, i∈L

theorem even (w : ι → Pt n) (u : ι → Bool) (L : List ι) :
    Even (value w u L) := by
  induction L with
  | nil => exact fun _ _ => rfl
  | cons i L ih =>
    have h : Even (fun x => u i && cell (w i) x) := by
      cases e : u i with
      | false => exact fun _ _ => rfl
      | true => simpa using TraceSplit.even (w i)
    exact TraceSplit.combine h ih

end Ternary.TraceDefect
