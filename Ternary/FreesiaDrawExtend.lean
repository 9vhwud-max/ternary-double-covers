import Ternary.FreesiaScaleSecond

/-! Form a common fibre of several leading entries. -/
namespace Ternary.FreesiaDraw
open Cycle Lift
set_option maxHeartbeats 17170000
set_option maxRecDepth 17176

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPairs
open FreesiaScale
def common (P : List α → Prop) (x t : List α) := ∀ a ∈ x, P (a::t)

noncomputable def firsts (X : List α) (P : List α → Prop) (t : List α) :=
  total X (fun a => test (P (a::t)))

theorem firsts_sum (X : List α) (P : List α → Prop) (k : Nat) :
    total (sample k X) (firsts X P) = amount X (k+1) P := by
  unfold amount firsts
  rw [sample_sum,transpose]

theorem common_sum (X : List α) (P : List α → Prop) (k q : Nat) :
    total (sample q X) (fun x => amount X k (common P x)) =
      total (sample k X) (fun t => firsts X P t ^ q) := by
  unfold amount common firsts
  rw [transpose]
  exact equal_on _ (fun t _ => all_draws X (fun a => P (a::t)) q)

end Ternary.FreesiaDraw
