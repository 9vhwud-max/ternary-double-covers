import Ternary.FreesiaAttachOff

/-! Reassemble the relation on the full cube. -/
namespace Ternary.FreesiaAttach
open Cycle Lift
set_option maxHeartbeats 17240000
set_option maxRecDepth 17246

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPairs
open FreesiaScale
open FreesiaDraw
open FreesiaPaint
open FreesiaMajority
open FreesiaTable
open FreesiaVector
open FreesiaRecord
open FreesiaTwins
theorem restore {f : InkAt α β} {x : List α} {P R : List α → Prop}
    {A : List (List α)} (hx : Fixed x P R f) (h : Aligned R (bundle f x) A)
    {a b : α} (ha : a ∈ x) (hb : b ∈ x)
    (same : signature f A a=signature f A b) :
    Aligned P f ([a,b]::A) := by
  refine ⟨?_,off hx h ha hb same⟩
  rw [Dotterel.front]
  exact fun i hi t ht => hx.1 t (h.1 t ht) i (both ha hb hi)

end Ternary.FreesiaAttach
