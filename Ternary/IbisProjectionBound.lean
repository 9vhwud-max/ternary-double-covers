import Ternary.IbisWholeCost

/-! Dimension and strict dimension bounds for any odd region. -/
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
theorem bound (L : List (Box n)) : dim (shade L)≤L.length := by
  have p := Nat.le_trans (IbisStrict.total _) (IbisWhole.total L)
  rw [Nat.mul_comm L.length] at p
  exact Nat.le_of_mul_le_mul_left p (Nat.pow_pos (by decide))

theorem strict (v : Live (shade L)) (h : Loose L) : dim (shade L)+1≤L.length :=
  IbisStrict.integer v (IbisWhole.balanced h)

theorem exactWeight (e : dim (shade L)=L.length) : E (shade L)+O (shade L)=L.length*2^n := by
  have p := IbisStrict.total (shade L)
  rw [e,Nat.mul_comm] at p
  exact Nat.le_antisymm (IbisWhole.total L) p

end Ternary.IbisProjection
