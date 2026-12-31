import Ternary.ReefSlotsCancel

/-! Equal readouts at a common destination. -/
namespace Ternary.ReefSlots
open Cycle Lift
set_option maxHeartbeats 9800000
set_option maxRecDepth 9806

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
structure Same (N : Nat) (S : Meter X) (x y : X.board.Key) : Prop where
  first : S.f x=S.f y
  index : S.b x=S.b y
  code : S.c x%N=S.c y%N

theorem reverse (e : Same N S x y) : Same N S y x :=
  ⟨e.first.symm,e.index.symm,e.code.symm⟩

theorem equal (p : Rise S x z d a b) (q : Rise S y z u v w)
    (e : Same N S x y) : d=u ∧ b=w :=
  BraidDeep.common p q e.first e.index

theorem resolve (u : Decoder N S) (m : goes X x z) (n : goes X y z)
    (e : Same N S x y) : x=y := u x y z m n e.first e.index e.code

end Ternary.ReefSlots
