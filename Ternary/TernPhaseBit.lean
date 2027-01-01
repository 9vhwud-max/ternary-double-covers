import Ternary.TernVoltLinear

/-! Integer representatives of a binary sum at half a modulus. -/
namespace Ternary.TernPhase
open Cycle Lift
set_option maxHeartbeats 11490000
set_option maxRecDepth 11496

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
def bit (t : Bool) := if t then 1 else 0

theorem xor (a b : Bool) (r s k : Nat) (p : r%(2*k)=k*bit a)
    (q : s%(2*k)=k*bit b) (h : 0<k) : (r+s)%(2*k)=k*bit (a ^^ b) := by
  rw [Nat.add_mod,p,q]
  cases a <;> cases b <;> simp [bit]
  · exact Nat.mod_eq_of_lt (by omega)
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [show k+k=2*k by omega,Nat.mod_self]

theorem three (a b c : Bool) (r s t k : Nat) (p : r%(2*k)=k*bit a)
    (q : s%(2*k)=k*bit b) (u : t%(2*k)=k*bit c) (h : 0<k) :
    (r+s+t)%(2*k)=k*bit (a ^^ b ^^ c) :=
  xor _ _ _ _ _ (xor _ _ _ _ _ p q h) u h

end Ternary.TernPhase
