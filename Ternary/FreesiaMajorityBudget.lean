import Ternary.FreesiaPaintAligned

/-! Charge each word to its own colour. -/
namespace Ternary.FreesiaMajority
open Cycle Lift
set_option maxHeartbeats 17190000
set_option maxRecDepth 17196

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPairs
open FreesiaScale
open FreesiaDraw
open FreesiaPaint
def fibre (P : List α → Prop) (g : List α → β) (b : β) (t : List α) :=
  P t ∧ g t=b

theorem colour_sum (X : List α) (k : Nat) (P : List α → Prop)
    (g : List α → β) (C : List β) (hg : ∀ t, g t ∈ C) :
    amount X k P ≤ total C (fun b => amount X k (fibre P g b)) := by
  unfold amount
  rw [transpose C]
  apply total_le
  intro t _
  have u := total_at (fun b => test (fibre P g b t)) (hg t)
  simpa only [fibre,and_true] using u

theorem sum_peak (f : β → Nat) (C : List β) :
    total C f ≤ C.length*peak C f := by
  have e := total_le C f (fun _ => peak C f) (fun _ a => peak_le f a)
  rw [total_const,Nat.mul_comm] at e
  exact e

end Ternary.FreesiaMajority
