import Ternary.FoldDry
import Ternary.FoldTrace

namespace Ternary.FoldEx
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open scoped Classical
set_option maxHeartbeats 4000000


open Active.Refine.Foot
private theorem shiftB : ∀ i : Fin 5, flip b x i.succ = arm i (some 1) := by
  intro i;have e : switch (axis b i.succ) (axis x i.succ) = some 1 := by revert i;decide +kernel
  unfold Chart.flip;rw [e];rfl

private theorem shiftC : ∀ i : Fin 5, flip c x i.succ = arm i (some 2) := by
  intro i;have e : switch (axis c i.succ) (axis x i.succ) = some 2 := by revert i;decide +kernel
  unfold Chart.flip;rw [e];rfl

private theorem axisIn {i : Fin 6} (h : Gold L i x) : ∃ j : Fin 5, i=j.succ := by
  cases i using Fin.cases with
  | zero => exact (noZero h).elim
  | succ j => exact ⟨j,rfl⟩

private theorem regular (v : Box 6) (a : Fin 3)
    (eq : ∀ i : Fin 5, flip v x i.succ = arm i (some a)) : Regular L x v := by
  intro i g j q
  obtain ⟨i,rfl⟩ := axisIn g
  rw [eq] at q ⊢
  cases j using Fin.cases with
  | zero => exact (dead _ _ q).elim
  | succ j => exact ⟨q,lightRay i j _ ((service5 i j _).mp q)⟩

private theorem quiet (v : Box 6) (a : Fin 3)
    (eq : ∀ i : Fin 5, flip v x i.succ = arm i (some a)) : Quiet L x v := by
  intro i j gi gj ne
  obtain ⟨i,rfl⟩ := axisIn gi
  obtain ⟨j,rfl⟩ := axisIn gj
  have z : switch (axis v j.succ) (axis x j.succ) = some a := by
    have m := congrArg (fun y : Window 6 => axis y j.succ) (eq j)
    change axis (put x j.succ _) j.succ = axis (put x j.succ (some a)) j.succ at m
    rwa [axis_put_self,axis_put_self] at m
  rw [eq]
  change count L (flip v (put x i.succ (some a)) j.succ) ≤ 2
  unfold Chart.flip;rw [axis_put_other _ _ _ _ ne,z]
  exact flatLight (stay (stay startFlat (Fin.succ_ne_zero _) _) (Fin.succ_ne_zero _) _)

theorem paired : Centre L x b c := by
  have sz : count L x = 2 := by rw [←central 0,masses];rfl
  have sub (v : Box 6) (m : v ∈ layer (.one 0) Active.Wheel.seed) : v ∈ L := by
    obtain ⟨t,h,rfl⟩ := List.mem_map.mp m
    apply List.mem_append_left;apply List.mem_append_left
    apply List.mem_append_left;apply List.mem_append_left
    apply List.mem_map.mpr;exact ⟨t,List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ h)),rfl⟩
  refine ⟨sz,Carrier.marked.mpr ⟨sub b List.mem_cons_self,rfl⟩,
    Carrier.marked.mpr ⟨sub c (List.mem_cons_of_mem _ List.mem_cons_self),rfl⟩,?_⟩
  intro e
  have z : (Side.omitOne 2) = .omitOne 1 := congrArg (fun v : Box 6 => axis v 1) e
  have := Side.omitOne.inj z;omega

theorem peak : HubBox.Peak L x b c :=
  ⟨double,bound,paired,by rw [bill24];decide,regular _ _ shiftB,regular _ _ shiftC,
    quiet _ _ shiftB,quiet _ _ shiftC⟩

theorem cycle : HubBox.Wheel L x b Fin.succ := by
  refine ⟨fun _ _ e => Fin.succ_inj.mp e,gold,?_⟩
  intro i;rw [shiftB,service5,service5];exact arcs i

theorem allStar : count L (at5 (none,none,none,none,none,())) = 40 := by
  apply (sync _).trans; decide +kernel

theorem example6 :
    Double L ∧ Five L ∧ HubBox.Peak L x b c ∧ HubBox.Wheel L x b Fin.succ ∧
    (∀ i, ¬Spans L x b c (rot Fin.succ i)) ∧ (secondaries L x b c Fin.succ).length = 6 ∧
    Junction.bill L x = 24 ∧ (∀ a l v r, Purse.tariff2345 L a l v r x = 480) :=
  ⟨double,bound,peak,cycle,noPanel,by rw [sixOnly];rfl,bill24,dryAny⟩

end Ternary.FoldEx
