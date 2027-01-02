import Ternary.KolkwitziaPaidCount

/-! Average any fixed-length, pointwise fibre inequality. -/
namespace Ternary.KolkwitziaDual
open Cycle Lift
set_option maxHeartbeats 19490000
set_option maxRecDepth 19496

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
open KolkwitziaSum
open KolkwitziaBound
open KolkwitziaCharge
open KolkwitziaPair
open KolkwitziaTail
open KolkwitziaPaid

def Point (X : List α) (P : List α → Prop) (k q n F : Nat) (g : List (List α) → Nat) :=
  ∀ x : List α, x.length=q →
    X.length^(2*k)*amount X k (common P x)^n ≤
    (X.length^k)^n*(F*collect X k g x)

theorem average {X : List α} {P : List α → Prop} {F : Nat} {g : List (List α) → Nat}
    (hn : 0<n) (h : Point X P k q n F g) :
    X.length^q*X.length^(2*k)*
      (total (sample q X) (fun x => amount X k (common P x)))^n ≤
    (X.length^q*X.length^k)^n * (F*total (sample q X) (collect X k g)) := by
  have a := FreesiaMix.moment_on (sample q X) (fun x => amount X k (common P x))
    (fun x => F * collect X k g x) _ _ hn (fun _ hx => h _ (sample_len hx))
  rw [total_scale,sample_card] at a
  exact a

end Ternary.KolkwitziaDual
