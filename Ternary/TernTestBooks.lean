import Ternary.TernTestPair

/-! Two separate receipts for any visible pattern. -/
namespace Ternary.TernTest
open Cycle Lift
set_option maxHeartbeats 11550000
set_option maxRecDepth 11556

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
open TernShift (level height Paired Dark Visible)
open IbisWhole (shade)
theorem bill (L : List (Box n)) :
    2*(L.map fun g => E (sig g)).sum=2^n*(L.length+pairs L) ∧
    2*(L.map fun g => O (sig g)).sum+2^n*pairs L=2^n*L.length := by
  induction L with
  | nil => simp [pairs]
  | cons b L ih =>
    have h := leaf b
    unfold pairs at *
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one] at *
    omega

theorem parity (p : Paired L) (u : Visible L X) :
    4*E X≤2^n*(L.length+pairs L) ∧ 4*O X+2^n*pairs L≤2^n*L.length := by
  have v : 2*E X≤(L.map fun g => E (sig g)).sum := TernWire.chargeBound p u false
  have w : 2*O X≤(L.map fun g => O (sig g)).sum := TernWire.chargeBound p u true
  have h := bill L
  omega

end Ternary.TernTest
