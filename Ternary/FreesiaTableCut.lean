import Ternary.FreesiaTableEntries

/-! Refine by a single common head table. -/
namespace Ternary.FreesiaTable
open Cycle Lift
set_option maxHeartbeats 17200000
set_option maxRecDepth 17206

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPairs
open FreesiaScale
open FreesiaDraw
open FreesiaPaint
open FreesiaMajority
theorem freeze (X : List α) (k : Nat) (x : List α) (P : List α → Prop)
    (C : List β) {f : InkAt α β} (v : Coloured C f) :
    ∃ R, Fixed x P R f ∧ amount X k (common P x) ≤
      C.length^(x.length*x.length) * amount X k R := by
  have pal (t : List α) : entries f x t ∈ sample (product x x).length C :=
    paint C (product x x) (fun p => f (p.1::t) p.2) (fun _ => v _ _)
  obtain ⟨z,h⟩ := choose_class X k (common P x) (entries f x) _ pal
  rw [sample_card,product_size] at h
  exact ⟨_,fix_table P f x z,h⟩

end Ternary.FreesiaTable
