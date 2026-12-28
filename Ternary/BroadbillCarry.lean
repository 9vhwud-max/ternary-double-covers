import Ternary.BroadbillTests

/-! Carry an odd support along the specified path of cuts. -/
namespace Ternary.Broadbill
open Lower Chart
set_option maxHeartbeats 2870000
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
theorem unlift {x : Window (d+1)} (w : Along ((j,u)::relabel (old j) X) x) :
    ∃ y, Along X y ∧ x=extendAt y j u := by
  obtain ⟨y,m⟩ := peel x j
  have t : axis x j=u := w _ List.mem_cons_self
  rw [t] at m
  refine ⟨y,?_,m⟩
  intro e h
  have a : axis x (old j e.1)=e.2 := w _
    (List.mem_cons_of_mem _ (relabel_mem.mpr ⟨e,h,rfl⟩))
  rw [m,old_window] at a
  exact a

theorem thread_cut (r : Thread L V ((j,u)::relabel (old j) X)) :
    Thread (takeCut L j u) (takeCut V j u) X := by
  constructor
  · rintro x t ⟨k,f,y⟩
    rw [←count_cut]
    exact r.clear _ (lift_along t j u) ⟨old j k,lift_free f j u,(old_window _ _ _ _).trans y⟩
  · intro x t a
    rw [←count_cut] at a ⊢
    exact r.enters _ (lift_along t j u) a
  obtain ⟨x,t,a⟩ := r.used
  obtain ⟨w,c,rfl⟩ := unlift t
  exact ⟨w,c,by rw [←count_cut];exact a⟩

theorem at_end (r : Thread A B []) : Vein A B := by
  refine ⟨?_,fun x => r.enters x (by simp [Along]),?_⟩
  · rintro x ⟨i,z⟩
    exact r.clear x (by simp [Along]) ⟨i,by simp [Free],z⟩
  obtain ⟨x,_,m⟩ := r.used
  exact ⟨x,m⟩

theorem end_series (r : Sealed A []) : Series A := by
  obtain ⟨f,g⟩ := r.plan
  have z : SpareAxes A []=Solo A := by funext i;simp [SpareAxes,Free]
  exact ⟨f,z ▸ g⟩

theorem end_tests (h : Outer A M []) : CheckAt A M 1 := by
  intro w v
  obtain ⟨i,y⟩ := v.resolve_left (by decide)
  exact h w (by simp [Along]) ⟨i,by simp [Free],y⟩

end Ternary.Broadbill
