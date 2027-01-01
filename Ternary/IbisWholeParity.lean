import Ternary.IbisExteriorEqual

/-! Boolean weight of the region of odd coverage. -/
namespace Ternary.IbisWhole
open Cycle Lift
set_option maxHeartbeats 11030000
set_option maxRecDepth 11036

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
def shade (L : List (Box n)) : Set n := fun x => decide (tally L (point x)%2=1)

theorem zero (n : Nat) : shade ([] : List (Box n))=IbisPrice.nil n := rfl

theorem cons (g : Box n) (L : List (Box n)) :
    shade (g::L)=IbisSlice.add (sig g) (shade L) := by
  funext x
  have h : tally (g::L) (point x)=hit g (point x)+tally L (point x) := rfl
  simp only [shade,IbisSlice.add,sig,h]
  rcases TracePoint.binary g (point x) with z|z <;>
    have e : tally L (point x)%2=0 ∨ tally L (point x)%2=1 := by omega
  all_goals rcases e with j|j <;> simp [z,Nat.add_mod _ _ 2,j]

theorem single (L : List (Box n)) (h : ∀ p, tally L p≤1) :
    shade L x=true ↔ TraceVolume.Region L x := by
  have e := h (point x)
  simp only [shade,decide_eq_true_eq,TraceVolume.Region]
  omega

end Ternary.IbisWhole
