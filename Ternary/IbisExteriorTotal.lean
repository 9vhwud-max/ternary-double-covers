import Ternary.IbisSpanWeights

/-! Every proper box pays the same total parity cost. -/
namespace Ternary.IbisExterior
open Cycle Lift
set_option maxHeartbeats 11020000
set_option maxRecDepth 11026

open TraceLine (Pt Even)
open TraceList (Null Total Free)
open TraceShell (grow)
variable {n : Nat} {x y : Pt n} {a b c : Fin 3} {t : Fin n}
variable {A B C D : List (Pt n)} {F G X Y Z : Pt n → Bool}
open IbisRegion (Set Within Reads Basis rank)
open IbisOrder (cup)
variable {P : Set (n+1)}
open IbisLift (part)
open IbisPrice (full)
open IbisThree (trace spread)
open IbisSlice (comp)
open IbisWide (E O wt)
open IbisSettle (Win read oddStars)
open IbisWindow (windows)
open IbisNonzero (Live)
open IbisFour (dim Supported)

open TracePoint (point pair)
variable {g q : Box n} {L M : List (Box n)}
open IbisBound (sig)
open TraceStar (Loose)
theorem cost (g : Box n) : E (sig g)+O (sig g)=2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨s,g⟩ := g
    have z := ih g
    rw [Nat.pow_succ]
    cases s with
    | one a => rw [(IbisSpan.one a g).1,(IbisSpan.one a g).2]; omega
    | omitOne a => rw [(IbisSpan.two a g).1,(IbisSpan.two a g).2]; omega

theorem pure (x : Pt n) : E (sig (pair x))=2^n ∧ O (sig (pair x))=0 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    let y : Pt n := fun i => x i.succ
    have h := ih y
    rw [pair,(IbisSpan.two _ _).1,(IbisSpan.two _ _).2,Nat.pow_succ]
    change 2 * E (sig (pair y))=2^n*2 ∧ 2 * O (sig (pair y))=0
    omega

end Ternary.IbisExterior
