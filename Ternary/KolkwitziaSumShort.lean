import Ternary.KolkwitziaSelectBundle

/-! A tail has at most one successful head per signature unless it earns a pair. -/
namespace Ternary.KolkwitziaSum
open Cycle Lift
set_option maxHeartbeats 19430000
set_option maxRecDepth 19436

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k t : Nat}
open FreesiaPairs FreesiaScale FreesiaPaint FreesiaDraw FreesiaVector
open FreesiaTable FreesiaMatched FreesiaRecord FreesiaTwins FreesiaCount
open KolkwitziaLookup KolkwitziaScore KolkwitziaSquare
open KolkwitziaEqual
open KolkwitziaCommon
open KolkwitziaWinner
open KolkwitziaEntry
open KolkwitziaRecord
open KolkwitziaLayer
open KolkwitziaBridge
open KolkwitziaSubset
open KolkwitziaSelect

theorem force_pay {C : List β} {f : InkAt α β} {x : List α} {P R : List α → Prop}
    {A : List (List α)} (v : Coloured C f) (hx : Fixed x P R f)
    (many : C.length^A.flatten.length <
      total x (fun a => test (Aligned R (restrictLabel f a) A))) :
    1 ≤ forward (price P f A) x := by
  classical
  let b (a : α) := decide (Aligned R (restrictLabel f a) A)
  have h : C.length^A.flatten.length<(x.filter b).length := by
    rw [count_filter] at many
    exact many
  have sub : x.filter b ⊆ x := fun _ ha => (List.mem_filter.mp ha).1
  have good : Aligned R (bundle f (x.filter b)) A := by
    apply bundle_ok (Nat.lt_of_le_of_lt (Nat.zero_le _) h)
    exact fun _ ha => of_decide_eq_true (List.mem_filter.mp ha).2
  have t := pay v (inherit_fixed hx sub) h
  rw [yes good] at t
  exact Nat.le_trans t (filter_forward x b _)

end Ternary.KolkwitziaSum
