import Ternary.LantanaPruneSize

/-! A vector-aligned tail charges the full signature excess. -/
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

theorem all_excess {C : List β} {f : InkAt α β} {x : List α} {P R : List α → Prop}
    {A : List (List α)} (v : Coloured C f) (hx : Fixed x P R f)
    (h : Aligned R (bundle f x) A) :
    x.length ≤ C.length^A.flatten.length + forward (price P f A) x := by
  have a := excess (price P f A) (signature f A) x (sample A.flatten.length C)
    (fun i _ => signature_in v A i) (by
      intro i hi j hj same
      rw [FreesiaMatched.price,yes (FreesiaAttach.restore hx h hi hj same)]
      decide)
  rw [sample_card] at a
  exact a

end Ternary.LantanaRepresentatives
