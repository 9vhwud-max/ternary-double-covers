import Ternary.FuchsiaOverlapPoint

/-! The physical count is the ordinary intersection cardinality. -/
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
theorem bare (x : Window n) (B : Box n) (u : 0<seen false x B) :
    ∃ y, embed y=x := by
  induction n with
  | zero => exact ⟨(),rfl⟩
  | succ n ih =>
    rw [seen] at u
    have h := Nat.pos_of_mul_pos_right u
    obtain ⟨y,g⟩ := ih x.2 B.2 (Nat.pos_of_mul_pos_left u)
    cases e : x.1 with
    | none => simp [see,e] at h
    | some t =>
      refine ⟨(t,y),?_⟩
      exact Prod.ext e.symm g

theorem count (B C : Box n) :
    common false B C=trits (fun x => hit B x * hit C x) := by
  unfold common
  rw [erase _ (fun x h => bare x B (Nat.pos_of_mul_pos_right h))]
  simp only [physical]

end Ternary.FuchsiaOverlap
