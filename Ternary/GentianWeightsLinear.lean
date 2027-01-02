import Ternary.GentianZoneSplit

/-! Linearity and comparison on a single marked cube. -/
namespace Ternary.GentianWeights
open Cycle Lift
set_option maxHeartbeats 17880000
set_option maxRecDepth 17886

open Lower Chart FuchsiaSpread FuchsiaRule FuchsiaLetters
variable {n t m a H R : Nat} {v : Bool} {s e : Side} {x : Window n}
variable {B C : Box n} {A : List (Box n)} {α : Type} {L U : List α}
open GentianZone
theorem plus (B : Box n) (f g : Window n → Nat) :
    within B (fun x => f x+g x)=within B f+within B g := by
  simp only [within,Nat.mul_add,census_add]

theorem times (B : Box n) (k : Nat) (f : Window n → Nat) :
    within B (fun x => k*f x)=k*within B f := by
  unfold within
  rw [←census_mul]
  apply congrArg
  funext x
  exact Nat.mul_left_comm _ _ _

theorem mono (B : Box n) {f g : Window n → Nat} (h : ∀ x, f x≤g x) :
    within B f≤within B g :=
  census_mono 1 1 fun x => Nat.mul_le_mul_left _ (h x)

end Ternary.GentianWeights
