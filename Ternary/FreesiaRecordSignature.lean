import Ternary.FreesiaRecordDefault

/-! A signature uses one colour per tail position, not per path. -/
namespace Ternary.FreesiaRecord
open Cycle Lift
set_option maxHeartbeats 17220000
set_option maxRecDepth 17226

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPairs
open FreesiaScale
open FreesiaDraw
open FreesiaPaint
open FreesiaMajority
open FreesiaTable
open FreesiaVector
noncomputable def signature (f : InkAt α β) (A : List (List α)) (a : α) :=
  A.flatten.map (fun b => f (a::avoid A b) b)

theorem signature_in {f : InkAt α β} {C : List β} (v : Coloured C f)
    (A : List (List α)) (a : α) :
    signature f A a ∈ sample A.flatten.length C :=
  paint _ _ (fun b => f (a::avoid A b) b) (fun _ => v _ _)

theorem read_off {f : InkAt α β} {x : List α} {R : List α → Prop}
    {A : List (List α)} (h : Aligned R (bundle f x) A)
    {a : α} (ha : a ∈ x) {b : α} (hb : b ∈ A.flatten)
    {t : List α} (ht : t ∈ paths A) (mt : b ∉ t) :
    f (a::t) b=f (a::avoid A b) b :=
  unpack h ha hb ht (avoids ht mt).1 mt (avoids ht mt).2

end Ternary.FreesiaRecord
