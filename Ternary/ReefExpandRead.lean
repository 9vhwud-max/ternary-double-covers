import Ternary.ReefPackChild

/-! The joint decoder is preserved when attaching a new child. -/
namespace Ternary.ReefExpand
open Cycle Lift
set_option maxHeartbeats 9830000
set_option maxRecDepth 9836

open ForkBoard (Floor tensor)
open ForkSeat (Seat)
open GrovePath (Entry Sound Move)
open GroveStage (Short Aligned)
open GroveBulk (Portal)
open BraidLine (attach)
open BraidSites (Small combine)
open BraidPly (Family more expand)
open BraidHold (tree)
variable {k F A N h i j t d a b u v w : Nat} {X Y : Family}
open BraidDeep (Meter goes Rise Decoder Sync)
variable {S : Meter X} {T : Meter Y} {x y z : X.board.Key}
open BraidCover (Cert Limits)
open BraidSplit (Band Trace)
variable {a' b' d' : Nat} {l r : Y.board.Key}
open BraidLoop (Ready)
open BraidPlan (Via)
variable {l' r' : Y.board.Key}
open BraidSupply (connect)
open ReefSlots (Same)
theorem read (p : Ready k F N j S T) (s : Cert k F N h T) :
    Decoder N (connect k F j S T) := by
  rintro ⟨x,l⟩ ⟨y,l'⟩ ⟨z,r⟩ m n a b c
  have e : Same N (connect k F j S T) (x,l) (y,l') := ⟨a,b,c⟩
  rcases BraidSupply.classify m with ⟨u,g⟩|⟨u,w,t⟩
  · subst l
    rcases BraidSupply.classify n with ⟨v,q⟩|⟨v,q,d⟩
    · subst l'
      exact Prod.ext (ReefPulse.still p e u v) rfl
    exact False.elim (ReefPulse.mixed p s m n e u v q d)
  rcases BraidSupply.classify n with ⟨v,q⟩|⟨v,q,_⟩
  · subst l'
    exact False.elim (ReefPulse.mixed p s n m (ReefSlots.reverse e) v u w t)
  exact ReefPack.both p s m n e u v w q

end Ternary.ReefExpand
