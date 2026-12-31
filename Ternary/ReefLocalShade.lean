import Ternary.ReefMoveResidue

/-! Combining the three residues into one natural color. -/
namespace Ternary.ReefLocal
open Cycle Lift
set_option maxHeartbeats 9850000
set_option maxRecDepth 9856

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
def shade (k F N h : Nat) (S : Meter X) (x : X.board.Key) :=
  S.f x%F^h+F^h*(S.b x%k^h+k^h*(S.c x%N))

theorem pieces (p : 0<k) (q : 0<F)
    (e : shade k F N h S x=shade k F N h S y) :
    S.f x%F^h=S.f y%F^h ∧ S.b x%k^h=S.b y%k^h ∧ S.c x%N=S.c y%N := by
  obtain ⟨m,n⟩ := BraidSplit.split
    (Nat.mod_lt _ (show 0<F^h from Nat.pow_pos q)) (Nat.mod_lt _ (Nat.pow_pos q)) e
  exact ⟨m,BraidSplit.split (Nat.mod_lt _ (Nat.pow_pos p))
    (Nat.mod_lt _ (Nat.pow_pos p)) n⟩

end Ternary.ReefLocal
