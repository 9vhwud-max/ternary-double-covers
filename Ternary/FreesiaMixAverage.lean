import Ternary.FreesiaMixSupport

/-! Average the inductive cost before clearing denominators. -/
namespace Ternary.FreesiaMix
open Cycle Lift
set_option maxHeartbeats 17290000
set_option maxRecDepth 17296

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaScale FreesiaDraw FreesiaPaint FreesiaTable FreesiaVector FreesiaMatched FreesiaCount
open FreesiaRank
open FreesiaTail
theorem mixed {X : List α} (ih : Estimate X k (List β))
    (P : List α → Prop) (C : List β) {f : InkAt α β} (v : Coloured C f)
    (many : C.length^(2*k)<q) :
    X.length^q*X.length^(2*k)*
      (total (sample q X) (fun x => amount X k (common P x)))^rank k (C.length^q) ≤
    (X.length^q*X.length^k)^rank k (C.length^q) *
      (loss k C.length q * total (sample q X) (charges X k P f)) := by
  have h := moment_on (sample q X) (fun x => amount X k (common P x))
    (fun x => loss k C.length q * charges X k P f x) _ _ (rank_pos k (C.length^q))
    (fun _ hx => apply_tail ih P C v (sample_len hx) many)
  rw [total_scale,sample_card] at h
  exact h

end Ternary.FreesiaMix
