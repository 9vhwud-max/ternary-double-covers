import Ternary.FreesiaMatchedPayment

/-! Sum the cost over tail arrays for a fixed leading word. -/
namespace Ternary.FreesiaMatched
open Cycle Lift
set_option maxHeartbeats 17250000
set_option maxRecDepth 17256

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
open FreesiaAttach
noncomputable def charges (X : List α) (k : Nat) (P : List α → Prop)
    (f : InkAt α β) (x : List α) :=
  total (sample k (sample 2 X)) (fun A => forward (price P f A) x)

theorem charge_bound (X : List α) (k : Nat) {C : List β}
    {f : InkAt α β} {x : List α} {P R : List α → Prop}
    (v : Coloured C f) (hx : Fixed x P R f)
    (many : C.length^(2*k)<x.length) :
    cubes X k R (bundle f x) ≤ charges X k P f x := by
  apply total_le
  intro A ha
  exact pay v hx (by rw [(sample_wide ha).size,sample_len ha]; exact many)

end Ternary.FreesiaMatched
