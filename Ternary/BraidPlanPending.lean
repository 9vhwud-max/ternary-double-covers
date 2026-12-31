import Ternary.BraidPlanInitial

/-! Exact potential changes on the first surviving slot. -/
namespace Ternary.BraidPlan
open Cycle Lift
set_option maxHeartbeats 9770000
set_option maxRecDepth 9776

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
def Via (X : Family) (x z : X.board.Key) :=
  ∃ p, (X.rows x).slots[0]?=some p ∧ z∈p.zone

theorem pending (q : Ready k F N j S T) (s : Cert k F N h T)
    (e : Via X x z) : ∃ t, t<F ∧ Rise S x z t t 0 := by
  obtain ⟨p,l,g⟩ := e
  have a := List.mem_of_getElem? l
  have m : goes X x z := (X.sound x).inside p a z g
  obtain ⟨t,u,v,b,_,w⟩ := q.trace _ _ m
  obtain ⟨r,i,f,_⟩ := q.small _ p a z g
  have n := Nat.add_left_cancel (f.symm.trans b.first)
  subst r
  obtain ⟨rfl,rfl⟩ := BraidCount.short s w i
  exact ⟨_,i,b⟩

theorem recover (q : Ready k F N j S T) (p : Via X x z) (r : Via X y z)
    (e : S.f x=S.f y) : x=y := by
  obtain ⟨a,m,u⟩ := p
  obtain ⟨b,n,v⟩ := r
  exact q.aligned _ _ 0 a b m n z u v e

end Ternary.BraidPlan
