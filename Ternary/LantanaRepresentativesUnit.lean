import Ternary.LantanaRepresentativesWhole

/-! A separate leading pair for each success above the signature allowance. -/
namespace Ternary.LantanaRepresentatives
open Cycle Lift
set_option maxHeartbeats 19700000
set_option maxRecDepth 19706

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k t g s c : Nat}
open FreesiaPairs FreesiaScale FreesiaPaint FreesiaDraw FreesiaVector
open FreesiaTable FreesiaMatched FreesiaRecord FreesiaTwins FreesiaCount
open KolkwitziaLayer KolkwitziaBridge KolkwitziaSubset KolkwitziaSelect
open LantanaPrune

theorem unit_cap {C : List β} {f : InkAt α β} {x : List α} {P R : List α → Prop}
    (A : List (List α)) (v : Coloured C f) (hx : Fixed x P R f) :
    total x (fun a => test (Aligned R (restrictLabel f a) A)) ≤
    C.length^A.flatten.length + forward (price P f A) x := by
  classical
  let b (a : α) := decide (Aligned R (restrictLabel f a) A)
  rw [count_filter]
  change (x.filter b).length ≤ _
  by_cases h : 0<(x.filter b).length
  · have sub : x.filter b ⊆ x := fun _ ha => (List.mem_filter.mp ha).1
    have e : Aligned R (bundle f (x.filter b)) A := by
      apply bundle_ok h
      exact fun _ ha => of_decide_eq_true (List.mem_filter.mp ha).2
    exact Nat.le_trans (all_excess v (inherit_fixed hx sub) e)
      (Nat.add_le_add_left (filter_forward x b _) _)
  omega

end Ternary.LantanaRepresentatives
