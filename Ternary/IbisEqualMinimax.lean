import Ternary.IbisEqualUpper

/-! An optimal choice and an equally priced cut exist. -/
namespace Ternary.IbisEqual
open Cycle Lift
set_option maxHeartbeats 11110000
set_option maxRecDepth 11116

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
open IbisCriterion (Gate Bad)
open IbisCases (site scope Picks)
theorem necessary (p : Picks L A) (v : d≤rank (cup Y (scope A))) :
    Gate Y L d := by
  intro X u
  have q := IbisTilt.join (IbisTilt.trans u (IbisTilt.left X (scope A)))
    (IbisTilt.right X (scope A))
  exact Nat.le_trans v (Nat.le_trans (IbisPrice.mono q) (upper p X))

theorem criterion : Gate Y L d ↔ ∃ A, Picks L A ∧ d≤rank (cup Y (scope A)) :=
  ⟨IbisCases.sufficient,fun ⟨_,p,v⟩ => necessary p v⟩

theorem tight (Y : Set n) (L : List (Box n)) :
    ∃ A X, Picks L A ∧ Incl Y X ∧ rank (cup Y (scope A))=score L X := by
  suffices ∀ j, (∃ X, Incl Y X ∧ score L X≤j) →
      ∃ X, Incl Y X ∧ Gate Y L (score L X) by
    obtain ⟨X,a,h⟩ := this (score L Y) ⟨Y,IbisTilt.refl _,Nat.le_refl _⟩
    obtain ⟨A,p,t⟩ := IbisCases.sufficient h
    exact ⟨A,X,p,a,Nat.le_antisymm (necessary p (Nat.le_refl _) X a) t⟩
  intro j
  induction j with
  | zero =>
    rintro ⟨X,u,t⟩
    exact ⟨X,u,fun _ _ => Nat.le_trans t (Nat.zero_le _)⟩
  | succ j ih =>
    rintro ⟨X,u,t⟩
    by_cases h : ∃ W, Incl Y W ∧ score L W≤j
    · exact ih h
    refine ⟨X,u,?_⟩
    intro W a
    have q : ¬score L W≤j := fun g => h ⟨W,a,g⟩
    omega

end Ternary.IbisEqual
