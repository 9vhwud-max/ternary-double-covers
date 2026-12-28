import Ternary.FernbirdParity

/-! The common parity witnesses a thread in each of the three letter children. -/
namespace Ternary.Fernbird
open Lower Chart
set_option maxHeartbeats 2880000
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
open Broadbill CometInd
variable {x : Window d}
theorem touches (p : FlareCut.Balanced L) (a : Active.count (singles L j) x=0)
    (m : flow L j x%2=1) {k : Fin d} (b : axis x k=none) :
    Joint L j (old j k) := by
  intro v
  obtain ⟨c,f,t,z⟩ := colour_live p a m v
  exact ⟨c,f,t,by rw [←old_box];exact mark_one z b⟩

theorem represented {c : Box d} (t : c∈A) (z : 0<oddHit x c) :
    0<Active.count A x := by
  unfold Active.count
  induction A with
  | nil => contradiction
  | cons b A ih =>
    rw [total_cons]
    rcases List.mem_cons.mp t with rfl|t
    · omega
    have := ih t
    omega

theorem covered (p : FlareCut.Balanced L) (a : Active.count (singles L j) x=0)
    (m : flow L j x%2=1) (u : Fin 3) :
    0<Active.count (restrictList L j u) x := by
  obtain ⟨v,e,_⟩ := cover_two u u
  obtain ⟨b,hb,t,z⟩ := colour_live p a m v
  rw [←t] at e
  exact represented (letter_mem hb e) z

theorem transport (r : Sealed L ((j,none)::relabel (old j) X))
    (g : Matched L U ((j,none)::relabel (old j) X))
    (a : mass id (singles L j) X=0)
    (z : ¬Matched (singles L j) (singles U j) X) (v : Fin 3) :
    Thread (restrictList L j v) (column L j 0) X := by
  constructor
  · rintro w t ⟨k,f,b⟩
    have y := zero_marks a t
    rw [common r.even y]
    by_cases m : flow L j w%2=1
    · exact (first_closed r k f (touches r.even y m b)).elim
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

end Ternary.Fernbird
