import Ternary.IbisSpanShape

/-! Singleton heads equalize star costs and pair heads double them. -/
namespace Ternary.IbisSpan
open Cycle Lift
set_option maxHeartbeats 11010000
set_option maxRecDepth 11016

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
theorem one (a : Fin 3) (g : Box n) :
    E (sig (n:=n+1) (.one a,g))=E (sig g)+O (sig g) ∧
    O (sig (n:=n+1) (.one a,g))=E (sig g)+O (sig g) := by
  rw [IbisWide.even,IbisWide.odd,short]
  simp only [IbisBound.split]
  have e : a=0 ∨ a=1 ∨ a=2 := by omega
  rcases e with rfl|rfl|rfl <;>
    simp [Side.hit,(IbisWide.nil n).1,(IbisWide.nil n).2,Nat.add_comm]

theorem two (a : Fin 3) (g : Box n) :
    E (sig (n:=n+1) (.omitOne a,g))=2*E (sig g) ∧
    O (sig (n:=n+1) (.omitOne a,g))=2*O (sig g) := by
  rw [IbisWide.even,IbisWide.odd,long]
  simp only [IbisBound.split]
  have e : a=0 ∨ a=1 ∨ a=2 := by omega
  rcases e with rfl|rfl|rfl <;>
    simp [Side.hit,(IbisWide.nil n).1,(IbisWide.nil n).2,Nat.two_mul]

end Ternary.IbisSpan
