import Ternary.LeafjayLocal

/-! A forbidden permutation gives a zero-margin test. -/
namespace Ternary.Limetail
open Cycle Lift
set_option maxHeartbeats 7010000
set_option maxRecDepth 7016

open Rustywing (Hue)
open Amberwing Dawnfinch Emberjay
variable {d k : Nat}
open Treejay
open Nightsun
open Firelark
open Nightjay
open Thistlejay
open Archwing
open Waterjay
open Leafjay

abbrev Match := Hue × Hue × Hue

def banned (p : Match) (i : Hue) : Hue :=
  if i=0 then p.1 else if i=1 then p.2.1 else p.2.2

def distinct (p : Match) :=
  p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2

def table (p : Match) (i j : Hue) : Int :=
  if j=banned p i then -2 else 1

theorem centered (p : Match) (h : distinct p) : Centered (table p) := by
  intro i
  obtain ⟨a,b,c⟩ := p
  unfold distinct at h
  revert a b c i
  decide +kernel

theorem block (p : Match) (i : Hue) (s : Side) (h : tag s ≠ banned p i) :
    dot (table p i) s=sign s := by
  unfold table
  generalize banned p i=t at *
  cases s <;> rename_i c <;> revert c t <;> decide

theorem witness {P : Family d} {i j : Fin d} (p : Match) (h : distinct p)
    (a : ∀ b, P b → tag (coord b j) ≠ banned p (tag (coord b i))) :
    MatrixAt P i j :=
  ⟨table p,centered _ h,fun b m => block p _ _ (a b m)⟩

end Ternary.Limetail
