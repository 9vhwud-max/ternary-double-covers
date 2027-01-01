import Ternary.IbisProjectionBound

/-! Tight lists contain an all-pair box and all suffix costs are tight. -/
namespace Ternary.IbisProjection
open Cycle Lift
set_option maxHeartbeats 11040000
set_option maxRecDepth 11046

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
open IbisWhole (shade)
theorem hasPair (e : dim (shade L)=L.length) (u : L≠[]) :
    ∃ x : Pt n, pair x∈L := by
  apply Classical.byContradiction
  intro t
  have z : Loose L := by
    rintro g h x rfl
    exact t ⟨x,h⟩
  by_cases v : Live (shade L)
  · have h := strict v z
    omega
  have p := exactWeight e
  rw [IbisNonzero.dead v,(IbisWide.nil n).1,(IbisWide.nil n).2] at p
  have a := Nat.mul_pos (show 0<L.length by cases L with | nil => contradiction | cons => exact Nat.succ_pos _) (show 0<2^n from Nat.pow_pos (by decide))
  omega

theorem tailCost (e : E (shade (g::L))+O (shade (g::L))=(g::L).length*2^n) :
    E (shade L)+O (shade L)=L.length*2^n := by
  have a : E (shade (g::L))≤E (sig g)+E (shade L) := by
    rw [IbisWhole.cons]; exact IbisParity.sub _ _ _
  have b : O (shade (g::L))≤O (sig g)+O (shade L) := by
    rw [IbisWhole.cons]; exact IbisParity.sub _ _ _
  have c := IbisExterior.cost g
  have d := IbisWhole.total L
  rw [List.length_cons,Nat.succ_mul L.length] at e
  omega

end Ternary.IbisProjection
