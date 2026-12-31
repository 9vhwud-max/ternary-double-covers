import Ternary.ReefMoveCert

/-! Recovery of a short increment from two endpoints modulo its range. -/
namespace Ternary.ReefMove
open Cycle Lift
set_option maxHeartbeats 9840000
set_option maxRecDepth 9846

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
theorem lift {m n : Nat} (p : d<N) (q : u<N) (a : m+d=n+u)
    (b : m%N=n%N) : m=n := by
  have e := ReefSlots.append b d
  rw [a] at e
  have r := ReefSlots.left e
  rw [Nat.mod_eq_of_lt q,Nat.mod_eq_of_lt p] at r
  omega

theorem exactReads (s : Cert k F N h S) (m : goes X x z) (n : goes X y z)
    (p : S.f x%F^h=S.f y%F^h) (q : S.b x%k^h=S.b y%k^h) :
    S.f x=S.f y ∧ S.b x=S.b y := by
  obtain ⟨d,a,b,e,g⟩ := s.counted _ _ m
  obtain ⟨d',a',b',e',g'⟩ := s.counted _ _ n
  exact ⟨lift g.first g'.first (e.first.symm.trans e'.first) p,
    lift (BraidCover.third g) (BraidCover.third g') (e.index.symm.trans e'.index) q⟩

end Ternary.ReefMove
