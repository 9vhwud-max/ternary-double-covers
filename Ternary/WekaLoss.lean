import Ternary.WekaBudget

/-! Recover a common odd support at the first loss, allowing unrestricted assigned letters. -/
namespace Ternary.Weka
open Lower Chart
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
open Treecreeper
variable {X : Path (Fin d)} {j : Fin (d+1)} {u : Cut}
open Broadbill Fernbird
open CometInd
theorem witness_thread (r : Guard L ((j,none)::relabel (old j) X))
    (g : Matched L U ((j,none)::relabel (old j) X))
    (a : mass id (singles L j) X=0)
    (z : ¬Matched (singles L j) (singles U j) X) (v : Fin 3) :
    Thread (restrictList L j v) (column L j 0) X := by
  constructor
  · rintro w t ⟨k,f,b⟩
    have y := zero_marks a t
    rw [common r.even y]
    by_cases m : flow L j w%2=1
    · exact (stopped r k f (signal r.even y m b)).elim
    omega
  · intro w t m
    have y := zero_marks a t
    rw [common r.even y] at m
    exact covered r.even y m v
  obtain ⟨w,t,b⟩ : ∃ w, Along X w ∧ ¬Paid (singles L j) (singles U j) w := by
    apply Classical.byContradiction
    intro h
    exact z (fun w t => Classical.byContradiction fun e => h ⟨w,t,e⟩)
  refine ⟨w,t,?_⟩
  rw [common r.even (zero_marks a t)]
  exact released (g _ (lift_along t j none)) b

theorem rise (s : Valid X)
    (r : Guard L ((j,none)::relabel (old j) X))
    (t : Safe L U ((j,none)::relabel (old j) X))
    (g : Matched L U ((j,none)::relabel (old j) X))
    (c : mass id (singles L j) X=0) (z : ¬Matched (singles L j) (singles U j) X) :
    Goawaybird.Burst L U ((j,none)::relabel (old j) X) := by
  refine ⟨j,List.mem_cons_self,?_⟩
  intro v
  rw [Goawaybird.first,mass_cut,mass_cut,List.length_cons,relabel_len,Nat.succ_sub_succ_eq_sub]
  have y : Guard L ((j,some v)::relabel (old j) X) := by
    refine ⟨r.even,r.lower,by simp,?_⟩
    intro i k
    exact r.closed i (List.mem_cons_of_mem _ (List.mem_cons.mp k |>.resolve_left (by simp)))
  have q : Safe L U ((j,some v)::relabel (old j) X) := t
  exact (price s (descend y) (safe y q)).2 ⟨_,witness_thread r g c z v⟩

end Ternary.Weka
