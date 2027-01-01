import Ternary.HemlockRingAction

/-! Detecting a zero function by the four channels. -/
namespace Ternary.HemlockPeak
open Cycle Lift
set_option maxHeartbeats 13100000
set_option maxRecDepth 13106

open IbisSettle (Win)
open IbisWindow (windows front push)
open TraceList (Linear Null Free Total reduceAt)
open TernShift (Paired Dark)
open SkylitInside (total)
variable {n : Nat}
open HemlockGraph (Letter Band Gate Gates pay send collect)
variable {g : Gate} {D : Gates n} {F G H K : Band n}
variable {P Q : Band (n+1)} {w : Win n} {a : Letter} {L : List (Box n)}
open HemlockTrack (row parts diff Closed)
open HemlockSplit (form left right)
def vac (n : Nat) : Band n := fun _ => false

theorem test (g : Gate) (P : Band (n+1)) :
    P=vac (n+1) ↔ row P (some 0)=vac n ∧ left g P=vac n ∧
      right g P=vac n ∧ parts g P=vac n := by
  have h : left g (vac (n+1))=vac n := by funext w; simp [left,row,vac]
  have k : right g (vac (n+1))=vac n := by funext w; simp [right,row,vac]
  have r : parts g (vac (n+1))=vac n := by funext w; simp [parts,collect,pay,row,vac]
  constructor
  · rintro rfl
    exact ⟨rfl,h,k,r⟩
  rintro ⟨p,l,t,b⟩
  exact HemlockSplit.separate g p (l.trans h.symm) (t.trans k.symm) (b.trans r.symm)

theorem equal : Closed D F ↔ diff D F=vac n :=
  ⟨fun h => funext h,fun h w => congrFun h w⟩

end Ternary.HemlockPeak
