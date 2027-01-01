import Ternary.FreesiaRankWeight

/-! On the final row no table loss is needed. -/
namespace Ternary.FreesiaRank
open Cycle Lift
set_option maxHeartbeats 17270000
set_option maxRecDepth 17276

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaScale FreesiaDraw FreesiaPaint FreesiaTable FreesiaVector FreesiaMatched FreesiaCount
theorem tight_freeze (X : List α) (k : Nat) (x : List α) (P : List α → Prop)
    (C : List β) {f : InkAt α β} (v : Coloured C f) :
    ∃ R, Fixed x P R f ∧ amount X k (common P x) ≤
      tax k C.length x.length * amount X k R := by
  by_cases e : k=0
  · subst k
    refine ⟨fun t => common P x t ∧ t=[],⟨fun _ h => h.1,?_⟩,?_⟩
    · intro t ht u hu a _ b _
      rw [ht.2,hu.2]
    simp [tax,amount,sample_empty]
  simpa only [tax,ite_eq_right e] using freeze X k x P C v

theorem row_one (c : Nat) : rank 1 c=2 ∧ factor 1 c=1 := by
  simp [rank,factor,tax,FreesiaScale.cost,width]

end Ternary.FreesiaRank
