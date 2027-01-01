import Ternary.FuchsiaLettersHead

/-! Removing star positions from the census. -/
namespace Ternary.FuchsiaOverlap
open Cycle Lift
set_option maxHeartbeats 17620000
set_option maxRecDepth 17626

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
def trits : {n : Nat} → (Point n → Nat) → Nat
  | 0,f => f ()
  | n+1,f => trits (n:=n) (fun x => f (0,x)+f (1,x)+f (2,x))

theorem erase (f : Window n → Nat)
    (p : ∀ x, 0<f x → ∃ y, embed y=x) :
    census 1 1 f=trits (fun x => f (embed x)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have off : ∀ x, f (none,x)=0 := by
      intro x
      by_cases g : f (none,x)=0
      · exact g
      obtain ⟨y,u⟩ := p _ (by omega : 0<f (none,x))
      have bad : some y.1=(none : Cut) := congrArg Prod.fst u
      cases bad
    rw [census,trits]
    simp only [Nat.one_mul,off,Nat.zero_add,embed]
    apply ih
    intro x g
    have a (t : Fin 3) (u : 0<f (some t,x)) : ∃ y, embed y=x := by
      obtain ⟨y,h⟩ := p _ u
      exact ⟨y.2,congrArg Prod.snd h⟩
    by_cases q : 0<f (some 0,x)
    · exact a _ q
    by_cases r : 0<f (some 1,x)
    · exact a _ r
    exact a 2 (by omega)

end Ternary.FuchsiaOverlap
