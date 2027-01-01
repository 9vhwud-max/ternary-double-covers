import Ternary.FreesiaVectorPack

/-! Off-path agreement survives each coordinate projection. -/
namespace Ternary.FreesiaVector
open Cycle Lift
set_option maxHeartbeats 17210000
set_option maxRecDepth 17216

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPairs
open FreesiaScale
open FreesiaDraw
open FreesiaPaint
open FreesiaMajority
open FreesiaTable
theorem unpack {f : InkAt α β} {x : List α} {R : List α → Prop}
    {A : List (List α)} (h : Aligned R (bundle f x) A)
    {a : α} (ha : a ∈ x) {b : α} (hb : b ∈ A.flatten)
    {t u : List α} (ht : t ∈ paths A) (hu : u ∈ paths A)
    (mt : b ∉ t) (mu : b ∉ u) :
    f (a::t) b=f (a::u) b := by
  have e := h.2 _ hb _ ht _ hu mt mu
  unfold bundle at e
  exact read_vec e ha

end Ternary.FreesiaVector
