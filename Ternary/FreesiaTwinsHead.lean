import Ternary.FreesiaRecordSignature

/-! An avoided entry fixes the other leading choice. -/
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
theorem both {a b : α} {x : List α} (ha : a ∈ x) (hb : b ∈ x) :
    [a,b] ⊆ x := by
  intro i hi
  simp at hi
  rcases hi with rfl|rfl <;> assumption

theorem unique_head {a b i p s : α} (hi : i ∈ [a,b]) (hp : p ∈ [a,b])
    (hs : s ∈ [a,b]) (up : i≠p) (us : i≠s) : p=s := by
  simp at hi hp hs
  grind

theorem same_record {a b i j : α} {g : α → β}
    (e : g a=g b) (hi : i ∈ [a,b]) (hj : j ∈ [a,b]) : g i=g j := by
  simp at hi hj
  grind

end Ternary.FreesiaTwins
