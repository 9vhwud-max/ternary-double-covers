import Ternary.FuchsiaOverlapSize

/-! Counting four different kinds of local changes. -/
namespace Ternary.FuchsiaSpread
open Cycle Lift
set_option maxHeartbeats 17630000
set_option maxRecDepth 17636

open Lower Chart SorrelOrder
open SorrelStep (leak)
open SorrelBand (Fee Plan Symbol Positive)
open SorrelTotal (fee load)
open SorrelScale (product rate cash)
open SorrelConstant (shrink)
open SorrelSum (tot)
variable {m n j l k : Nat} {a b c : Rat}
variable {A : List (Box n)} {B C : Box n} {s e : Side} {v : Bool}
open FuchsiaBasis
open FuchsiaStep
open FuchsiaRows
open FuchsiaRule
open FuchsiaProduct
open FuchsiaLetters
def events (g : Side → Side → Nat) : {n : Nat} → Box n → Box n → Nat
  | 0,_,_ => 0
  | _+1,B,C => g B.1 C.1+events g B.2 C.2

abbrev distance (B C : Box n) := events diff B C
abbrev loss (B C : Box n) := events inLetter B C
abbrev contrary (B C : Box n) := events clash B C

theorem axisTotal (g : Side → Side → Nat) (B C : Box n) :
    events g B C=sumI (fun i => g (axis B i) (axis C i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [events,ih]
    rfl

theorem reverse (B C : Box n) :
    distance B C=distance C B ∧ contrary B C=contrary C B := by
  unfold distance contrary
  simp only [axisTotal]
  exact ⟨congrArg sumI (funext fun i => (symmetric (axis B i) (axis C i)).1),
    congrArg sumI (funext fun i => (symmetric (axis B i) (axis C i)).2)⟩

end Ternary.FuchsiaSpread
