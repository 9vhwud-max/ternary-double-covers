import Ternary.FreesiaTailLift

/-! Use the induction once for each sampled leading word. -/
namespace Ternary.FreesiaTail
open Cycle Lift
set_option maxHeartbeats 17280000
set_option maxRecDepth 17286

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaScale FreesiaDraw FreesiaPaint FreesiaTable FreesiaVector FreesiaMatched FreesiaCount
open FreesiaRank
theorem apply_tail {X : List α} (ih : Estimate X k (List β))
    (P : List α → Prop) (C : List β) {f : InkAt α β} (v : Coloured C f)
    {x : List α} (len : x.length=q) (many : C.length^(2*k)<q) :
    X.length^(2*k)*amount X k (common P x)^rank k (C.length^q) ≤
      (X.length^k)^rank k (C.length^q) *
        (loss k C.length q * charges X k P f x) := by
  obtain ⟨R,hx,h⟩ := tight_freeze X k x P C v
  have a := ih R _ _ (packed v x)
  rw [sample_card,len] at a
  rw [len] at h
  exact raise_cost h a (charge_bound X k v hx (len.symm ▸ many)) rfl

end Ternary.FreesiaTail
