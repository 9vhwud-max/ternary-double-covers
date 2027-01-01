import Ternary.TernWaveSides

/-! A single alternating lift on the product of actual sides. -/
namespace Ternary.TernWave
open Cycle Lift
set_option maxHeartbeats 11500000
set_option maxRecDepth 11506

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
def wave : {n : Nat} → Box n → Field n
  | 0, _, _ => 1
  | _+1, g, x => coeff g.1 (x 0)*wave g.2 (fun i => x i.succ)

theorem branch (s : Side) (g : Box n) (a : Fin 3) (x : Pt n) :
    wave (n:=n+1) (s,g) (grow a x)=coeff s a*wave g x := by
  simp [wave]

theorem modTwo (g : Box n) (x : Pt n) : wave g x%2=hit g (point x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (coeff g.1 (x 0)*wave g.2 (fun i => x i.succ))%2=
      g.1.hit (x 0)*hit g.2 (point (fun i => x i.succ))
    rw [Nat.mul_mod,reduce,ih,Nat.mod_eq_of_lt]
    have a := reduce g.1 (x 0)
    have b := ih g.2 (fun i => x i.succ)
    have t : g.1.hit (x 0)≤1 := by omega
    exact Nat.lt_succ_of_le (Nat.le_trans (Nat.mul_le_mul_left _ (show
      hit g.2 (point (fun i => x i.succ))≤1 by omega)) (by simpa using t))

theorem lifted (g : Box n) : TernPhase.Lifted 1 (wave g) (sig g) := by
  intro x
  change wave g x%2=1*TernPhase.bit (sig g x)
  simp [TernPhase.bit,sig,←modTwo]
  split <;> omega

end Ternary.TernWave
