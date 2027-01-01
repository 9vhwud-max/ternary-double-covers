import Ternary.TernFluxFactor

/-! A single alternating box is silent modulo four on every unmarked window. -/
namespace Ternary.TernFlux
open Cycle Lift
set_option maxHeartbeats 11510000
set_option maxRecDepth 11516

open TraceLine (Pt Even)
open TraceShell (grow)
open TracePoint (point pair)
open IbisRegion (Set rank)
open IbisSlice (comp add)
open IbisWide (E O wt)
open IbisSettle (Win read oddStars)
open IbisWindow (windows charge cost)
open IbisFour (dim Supported)
open IbisNonzero (Live)
open IbisBound (sig)
variable {n : Nat} {x y : Pt n} {a b c : Fin 3}
variable {X Y : Set n} {g q : Box n} {L M : List (Box n)} {w : Win n}
open TernVolt (Field integral)
open TernWave (wave coeff)
def Clean (v : Nat) := v%4=0 ∨ v%2=1

theorem product {r s : Nat} (p : Clean r) (q : Clean s) : Clean (r*s) := by
  rcases p with h|h
  · left; rw [Nat.mul_mod,h,Nat.zero_mul]
  rcases q with g|g
  · left; rw [Nat.mul_mod,g,Nat.mul_zero]
  right; rw [Nat.mul_mod,h,g]

theorem regular (g : Box n) (w : Win n) : Clean (integral (wave g) w) := by
  induction n with
  | zero => exact Or.inr rfl
  | succ n ih =>
    obtain ⟨s,g⟩ := g
    obtain ⟨a,w⟩ := w
    cases a with
    | some a =>
      rw [fixed]
      apply product _ (ih g w)
      cases s <;> simp only [coeff,Clean] <;> split <;> try decide
      split <;> decide
    | none =>
      rw [free]
      apply product _ (ih g w)
      cases s with
      | one b => rw [TernWave.short]; exact Or.inr rfl
      | omitOne b => rw [TernWave.long]; exact Or.inl rfl

theorem unmarked (h : read (sig g) w=false) : integral (wave g) w%4=0 := by
  have u := TernPhase.integrate (by decide) (TernWave.lifted g) w
  rw [h] at u
  exact (regular g w).resolve_right (by change _%2=0 at u; omega)

end Ternary.TernFlux
