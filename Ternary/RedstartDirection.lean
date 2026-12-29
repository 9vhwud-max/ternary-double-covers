import Ternary.ElepaioZero

/-! A specified pressure direction gives the three simultaneous lower bounds. -/
namespace Ternary.Redstart
open Lower Chart
set_option maxHeartbeats 3260000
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
variable {i : Fin d} {N : List (Box d)} {Y : Path (Fin d)}
open Songlark Treepie
open Tinkerbird
open Trogon Elepaio
/-- The direction itself, not the existence of some profitable replacement. -/
def Fires (A : List (Box d)) (X : Path (Fin d)) (i : Fin d) :=
  ∃ w, Along X w ∧ Weka.Pressure A i w

def Rich (A M : List (Box d)) (X : Path (Fin d)) (i : Fin d) :=
  ∀ v, 2^(d-X.length)+1 ≤ mass id A (replaceStar X i v)+mass id M (replaceStar X i v)

theorem thread (r : Weka.Guard L ((j,none)::relabel (old j) X))
    (a : mass id (singles L j) X=0)
    (z : Fires L ((j,none)::relabel (old j) X) j) (v : Fin 3) :
    Thread (restrictList L j v) (column L j 0) X := by
  constructor
  · rintro w t ⟨k,f,b⟩
    have y := zero_marks a t
    rw [Fernbird.common r.even y]
    by_cases m : flow L j w%2=1
    · exact (Weka.stopped r k f (Weka.signal r.even y m b)).elim
    omega
  · intro w t m
    have y := zero_marks a t
    rw [Fernbird.common r.even y] at m
    exact covered r.even y m v
  obtain ⟨w,t,b⟩ := z
  obtain ⟨x,c,rfl⟩ := unlift t
  refine ⟨x,c,?_⟩
  rw [Fernbird.common r.even (zero_marks a c)]
  exact ((Weka.exact_test r.even x j).mp b).2

theorem initial (s : Valid X) (r : Weka.Guard L ((j,none)::relabel (old j) X))
    (t : Safe L U ((j,none)::relabel (old j) X))
    (a : mass id (singles L j) X=0)
    (z : Fires L ((j,none)::relabel (old j) X) j) :
    Rich L U ((j,none)::relabel (old j) X) j := by
  intro v
  rw [Goawaybird.first,mass_cut,mass_cut,List.length_cons,relabel_len,Nat.succ_sub_succ_eq_sub]
  have y : Weka.Guard L ((j,some v)::relabel (old j) X) := by
    refine ⟨r.even,r.lower,by simp,?_⟩
    intro i k
    exact r.closed i (List.mem_cons_of_mem _ (List.mem_cons.mp k |>.resolve_left (by simp)))
  have q : Safe L U ((j,some v)::relabel (old j) X) := t
  exact (Weka.price s (Weka.descend y) (Weka.safe y q)).2 ⟨_,thread r a z v⟩

end Ternary.Redstart
