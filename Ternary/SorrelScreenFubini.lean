import Ternary.SorrelScreenRelabel

/-! Filling two disjoint sets of positions from independent words. -/
namespace Ternary.SorrelScreen
open Cycle Lift
set_option maxHeartbeats 15100000
set_option maxRecDepth 15106

variable {α ι : Type} {n m j k r : Nat} {a b : Rat}
open SorrelOrder
open SorrelColumn
open SorrelSum (tot)
open SorrelSeries (Letter)
open SorrelRestrict (third thirds)
open SorrelStep (leak)
open SorrelError (Face count)
open SorrelUnion (singletons vol span)
open SorrelVolume (tail low)
open SorrelOpener (stages band)
variable {A : List (Box n)}
open SorrelProfile (avg)
open SorrelVisual (patch)
open SorrelExtreme (bad charge)
open SorrelCore (Safe)
open SorrelSparse (toll Preserves)

open SorrelRank (loose singles relabel covers)
variable {x : Face n} {u v : Box n}
theorem average (x : Face n) (f : Point n → Rat) :
    avg (n:=n) (fun z => avg (n:=n) (fun y => f (covers x y z)))=avg f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have u := ih x.2 (fun a => f (0,a))
    have v := ih x.2 (fun a => f (1,a))
    have w := ih x.2 (fun a => f (2,a))
    cases e : x.1 with
    | none =>
      rw [avg,avg]
      simp only [avg,covers,patch,relabel,e,Option.isNone,ite_true,Option.getD,uniform,
        SorrelProfile.scale,SorrelProfile.plus] at *
      rw [u,v,w]
    | some a =>
      rw [avg,avg]
      simp only [avg,covers,patch,relabel,e,Option.isNone,Bool.false_eq_true,ite_false,Option.getD,uniform] at *
      rw [u,v,w]

end Ternary.SorrelScreen
