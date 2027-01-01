import Ternary.FuchsiaLocalSite

/-! A bound for any choice of witness sites. -/
namespace Ternary.FuchsiaSelect
open Cycle Lift
set_option maxHeartbeats 17730000
set_option maxRecDepth 17736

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
open FuchsiaSpread
open FuchsiaGain
open FuchsiaRecord
open FuchsiaBlocks
open FuchsiaCost
open FuchsiaMultiply
open FuchsiaCount
open FuchsiaLedger
open FuchsiaLocal
def Marked (v : Bool) (j : Nat) (A : List (Box n)) (B : Box n) (x : Window n) :=
  seen v x B=1 ∧ ∃ C∈A, seen v x C=1 ∧ Large v j B C

noncomputable def flag (p : Prop) : Nat := by
  classical
  exact if p then 1 else 0

theorem paidFlag {p : Prop} (r : p → 1≤j) : flag p≤j := by
  unfold flag
  split
  · exact r (by assumption)
  · exact Nat.zero_le _

theorem sites (h : Double A) (v : Bool) (j : Nat) (B : Box n) (D : Window n → Prop)
    (u : ∀ x, D x → Marked v j A B x) :
    low*2^j*census 1 1 (fun x => flag (D x))≤high*room v B := by
  apply Nat.le_trans _ (ordered h v j B)
  apply Nat.mul_le_mul_left
  rw [←integrate]
  apply census_mono
  intro x
  apply paidFlag
  intro p
  obtain ⟨b,C,c,d,e⟩ := u x p
  exact chargeAt c e b d

end Ternary.FuchsiaSelect
