import Ternary.TernShiftRegion

/-! Dark windows and the parity of their actual mark counts. -/
namespace Ternary.TernMeasure
open Cycle Lift
set_option maxHeartbeats 11530000
set_option maxRecDepth 11536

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
def count : List (Box n) → Win n → Nat
  | [], _ => 0
  | b::L, w => TernPhase.bit (read (sig b) w)+count L w

theorem blank (w : Win n) : read (IbisPrice.nil n) w=false := by
  have h := IbisParity.complementary (IbisPrice.full n) w
  rw [IbisSlice.compFull,IbisParity.fullHit] at h
  exact h

theorem parity (L : List (Box n)) (w : Win n) :
    count L w%2=TernPhase.bit (read (shade L) w) := by
  induction L with
  | nil => rw [IbisWhole.zero,blank]; rfl
  | cons b L ih =>
    rw [count,IbisWhole.cons,IbisSettle.linear,Nat.add_mod,ih]
    cases read (sig b) w <;> cases read (shade L) w <;> rfl

theorem dark : Dark L w ↔ count L w=0 := by
  induction L with
  | nil => simp [Dark,count]
  | cons b L ih =>
    simp only [Dark,List.forall_mem_cons] at ih ⊢
    rw [count,Nat.add_eq_zero_iff,←ih]
    cases read (sig b) w <;> simp [TernPhase.bit]

end Ternary.TernMeasure
