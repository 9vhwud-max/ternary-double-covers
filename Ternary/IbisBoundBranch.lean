import Ternary.IbisBoundBoxes

/-! Slices of a rectangular indicator select the tail or the empty region. -/
namespace Ternary.IbisBound
open Cycle Lift
set_option maxHeartbeats 11000000
set_option maxRecDepth 11006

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
theorem present {s : Side} (h : s.hit a=1) (g : Box n) :
    part (sig (n:=n+1) (s,g)) a=sig g := by
  funext x
  simp [part,sig,head,h]

theorem absent {s : Side} (h : s.hit a=0) (g : Box n) :
    part (sig (n:=n+1) (s,g)) a=IbisPrice.nil n := by
  funext x
  simp [part,sig,head,h,IbisPrice.nil]

theorem split (g : Box n) (s : Side) (a : Fin 3) :
    part (sig (n:=n+1) (s,g)) a=if s.hit a=1 then sig g else IbisPrice.nil n := by
  by_cases z : s.hit a=1
  · rw [ite_eq_left z,present z]
  have e : s.hit a=0 := by
    cases s <;> simp only [Side.hit] at z ⊢ <;> split at z <;> simp_all
  rw [ite_eq_right z,absent e]

end Ternary.IbisBound
