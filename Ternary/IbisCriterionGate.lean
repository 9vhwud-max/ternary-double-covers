import Ternary.IbisMasksUncross

/-! A failing tail cut after one removal must miss that occurrence. -/
namespace Ternary.IbisCriterion
open Cycle Lift
set_option maxHeartbeats 11090000
set_option maxRecDepth 11096

open TraceLine (Pt Even)
open TraceList (Null Total Free)
open IbisRegion (Set Within Reads Basis rank)
open IbisOrder (cup)
open IbisSlice (comp)
open IbisPrice (full)
open IbisFour (dim Supported)
open IbisBound (sig)
open IbisWhole (shade)
variable {n d : Nat} {x y : Pt n} {A B : List (Pt n)}
variable {X Y Z W U : Set n} {g : Box n} {L M : List (Box n)}
open IbisTilt (Incl cap)
open IbisMasks (mask fee score)
def Gate (Y : Set n) (L : List (Box n)) (d : Nat) :=
  ∀ X, Incl Y X → d≤score L X

def Bad (Y : Set n) (L : List (Box n)) (d : Nat) (X : Set n) :=
  Incl Y X ∧ score L X<d

theorem lift (h : Gate Y (g::L) d) (a : Incl Y X) :
    d≤score L X+mask g X := by
  have v := h X a
  unfold score at v ⊢
  rw [IbisMasks.cons] at v
  omega

theorem misses (h : Gate Y (g::L) d) (u : Bad Y L d X) : ¬Incl (sig g) X := by
  intro v
  have t := lift h u.1
  rw [IbisMasks.waived v] at t
  exact Nat.not_le_of_lt u.2 t

theorem union (h : Gate Y (g::L) d) (u : Bad Y L d X) (v : Bad Y L d Z) :
    Bad Y L d (cup X Z) := by
  refine ⟨IbisTilt.trans u.1 (IbisTilt.left _ _),?_⟩
  have a := lift h (IbisTilt.both u.1 v.1)
  have b := IbisMasks.small g (cap X Z)
  have c := IbisMasks.uncross L X Z
  have e := u.2
  have f := v.2
  omega

end Ternary.IbisCriterion
