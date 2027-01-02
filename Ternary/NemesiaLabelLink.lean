import Ternary.NemesiaExitStrict

/-! Represent each used parameter by its actual ternary box. -/
namespace Ternary.NemesiaLabel
open Cycle Lift
set_option maxHeartbeats 20730000
set_option maxRecDepth 20736

open Lower Chart
variable {α : Type} {d n k m : Nat} {X Y Z : List α}
open NemesiaColumn NemesiaTrace NemesiaChange NemesiaStage
variable {Q R : List (Col α)} {q : Col α} {D : Move α}

def Explains (q : Col α) (Y : List α) (b : α → Side) :=
  ∀ z ∈ Y, ∀ t, (b z).hit t=(q t z).toNat

def Matches (Y : List α) : {d : Nat} → List (Col α) → (α → Box d) → Prop
  | 0,Q,_ => Q=[]
  | _+1,[],_ => False
  | _+1,q::Q,B => Explains q Y (fun z => (B z).1) ∧
      Matches Y Q (fun z => (B z).2)

theorem suffix {B : α → Box (d+1)} (h : Matches Y (q::Q) B) :
    Matches Y Q (fun z => (B z).2) := by
  rw [Matches] at h
  exact h.2

end Ternary.NemesiaLabel
