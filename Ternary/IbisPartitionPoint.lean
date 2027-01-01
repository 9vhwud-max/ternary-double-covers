import Ternary.IbisPartitionMarks

/-! No repeated mark entails no repeated covered point. -/
namespace Ternary.IbisPartition
open Cycle Lift
set_option maxHeartbeats 11060000
set_option maxRecDepth 11066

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
def pin : {n : Nat} → Pt n → Win n
  | 0, _ => ()
  | _+1, x => (some (x 0),pin fun i => x i.succ)

theorem pinned (X : Set n) (x : Pt n) : read X (pin x)=X x := by
  induction n with
  | zero =>
    have e : x=IbisWide.origin := funext fun i => Fin.elim0 i
    rw [e]; rfl
  | succ n ih =>
    rw [pin,IbisSettle.fixed,ih,part,TraceShell.parts]

theorem value (L : List (Box n)) (x : Pt n) : marks L (pin x)=tally L (point x) := by
  induction L with
  | nil => rfl
  | cons g L ih =>
    change (if read (sig g) (pin x) then 1 else 0)+marks L (pin x)=
      hit g (point x)+tally L (point x)
    rw [ih,pinned]
    rcases TracePoint.binary g (point x) with t|t <;> simp [sig,t]

theorem partition (e : dim (shade L)=L.length) (p : Point n) : tally L p≤1 := by
  obtain ⟨x,rfl⟩ := TracePoint.onto p
  rw [←value]
  exact sparse e _

end Ternary.IbisPartition
