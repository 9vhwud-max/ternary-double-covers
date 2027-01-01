import Ternary.IbisExteriorTotal

/-! An actual singleton side forces a balanced split between the two parities. -/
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
theorem balanced (t : ∀ x : Pt n, pair x≠g) :
    2*E (sig g)=2^n ∧ 2*O (sig g)=2^n := by
  induction n with
  | zero => exact False.elim (t IbisWide.origin (by change (() : Unit)=g; rfl))
  | succ n ih =>
    obtain ⟨s,g⟩ := g
    rw [Nat.pow_succ]
    cases s with
    | one a =>
      rw [(IbisSpan.one a g).1,(IbisSpan.one a g).2,cost]
      omega
    | omitOne a =>
      have u : ∀ x : Pt n, pair x≠g := by
        rintro x rfl
        apply t (grow a x)
        rw [pair]
        simp
        rfl
      have z := ih u
      rw [(IbisSpan.two a g).1,(IbisSpan.two a g).2]
      omega

theorem eitherCost (g : Box n) :
    (2*E (sig g)=2^n ∧ 2*O (sig g)=2^n) ∨
    ((∃ x, pair x=g) ∧ E (sig g)=2^n ∧ O (sig g)=0) := by
  by_cases p : ∃ x, pair x=g
  · obtain ⟨x,rfl⟩ := p
    exact Or.inr ⟨⟨x,rfl⟩,pure x⟩
  exact Or.inl (balanced (fun x h => p ⟨x,h⟩))

end Ternary.IbisExterior
