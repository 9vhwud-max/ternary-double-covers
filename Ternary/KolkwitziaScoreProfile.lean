import Ternary.KolkwitziaScoreBucket

/-! Evaluate the total weight and the sum of squared class weights. -/
namespace Ternary.KolkwitziaScore
open Cycle Lift
set_option maxHeartbeats 19320000
set_option maxRecDepth 19326

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k t : Nat}
open FreesiaPairs FreesiaScale FreesiaPaint FreesiaDraw FreesiaVector
open FreesiaTable FreesiaMatched FreesiaRecord FreesiaTwins FreesiaCount
open KolkwitziaPalette

theorem bucket_mass (X : List α) {T : List β} (h : T.Nodup)
    {g : α → β} (v : ∀ x ∈ X, g x ∈ T) (w : α → Nat) :
    total T (bucket X g w)=total X w := by
  simpa using bucket_dot X h v w (fun _ => 1)

theorem bucket_square (X : List α) {T : List β} (h : T.Nodup)
    {g : α → β} (v : ∀ x ∈ X, g x ∈ T) (w : α → Nat) :
    total T (fun b => (bucket X g w b)^2) =
    total X (fun x => w x * bucket X g w (g x)) := by
  simpa only [Nat.pow_two] using bucket_dot X h v w (bucket X g w)

end Ternary.KolkwitziaScore
