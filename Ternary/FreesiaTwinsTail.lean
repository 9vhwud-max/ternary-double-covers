import Ternary.FreesiaTwinsHead

/-! Compare two heads on a tail letter using only one signature. -/
namespace Ternary.FreesiaTwins
open Cycle Lift
set_option maxHeartbeats 17230000
set_option maxRecDepth 17236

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
theorem by_record {f : InkAt α β} {x : List α} {R : List α → Prop}
    {A : List (List α)} (h : Aligned R (bundle f x) A)
    {a b i : α} (ha : a ∈ x) (hb : b ∈ x) (hi : i ∈ A.flatten)
    (same : signature f A a=signature f A b)
    {t u : List α} (ht : t ∈ paths A) (hu : u ∈ paths A)
    (mt : i ∉ t) (mu : i ∉ u) : f (a::t) i=f (b::u) i := by
  rw [read_off h ha hi ht mt,read_off h hb hi hu mu]
  unfold signature at same
  exact read_vec same hi

end Ternary.FreesiaTwins
