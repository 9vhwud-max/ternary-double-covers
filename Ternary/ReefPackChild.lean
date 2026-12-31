import Ternary.ReefPackParent

/-! Cancelling the parent and recovering the child origin. -/
namespace Ternary.ReefPack
open Cycle Lift
set_option maxHeartbeats 9820000
set_option maxRecDepth 9826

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
theorem child (s : Cert k F N h T) (c : goes Y l r) (g : goes Y l' r)
    (e : Same N (connect k F j S T) (x,l) (x,l')) (m : 0<F) : l=l' := by
  have f : S.f x+F*T.f l=S.f x+F*T.f l' := e.first
  have t := Nat.eq_of_mul_eq_mul_left m (Nat.add_left_cancel f)
  obtain ⟨d,a,b,i,_⟩ := s.counted _ _ c
  obtain ⟨d',a',b',i',_⟩ := s.counted _ _ g
  have u := BraidDeep.fixed s.sync i i' t
  have n : S.b x+j*T.a l+T.b l=S.b x+j*T.a l'+T.b l' := e.index
  rw [u] at n
  have q : (S.c x+T.c l)%N=(S.c x+T.c l')%N := e.code
  exact s.read _ _ _ c g t (Nat.add_left_cancel n) (ReefSlots.left q)

theorem both (p : Ready k F N j S T) (s : Cert k F N h T)
    (m : goes (more X Y) (x,l) (z,r)) (n : goes (more X Y) (y,l') (z,r))
    (e : Same N (connect k F j S T) (x,l) (y,l'))
    (a : Via X x z) (b : Via X y z) (c : goes Y l r) (g : goes Y l' r) :
    (x,l)=(y,l') := by
  obtain rfl := parent p s m n e a b c g
  obtain ⟨t,q,_⟩ := BraidPlan.pending p s a
  exact Prod.ext rfl (child s c g e (Nat.lt_of_le_of_lt (Nat.zero_le t) q))

end Ternary.ReefPack
