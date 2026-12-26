import Ternary.SkuaQuiet

/-! Deleting one grid direction, with changes to the base window. -/
namespace Ternary.Skua
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
open Heron Pine

theorem section_stamp (hj : J.Nodup) {i : Fin d} (hi : i∈J)
    (v : Window d) (x : Row) (z : Fin 3) :
    stamp J v (FiberPair.put x i.val z) = stamp (J.erase i) (child v i z) x := by
  apply shares.fixed
  intro j _
  by_cases e : i=j
  · subst j
    simp [read_stamp,hi,hj.not_mem_erase,FiberPair.put,child,axis_put_self]
  have hs : j ∈ J.erase i ↔ j ∈ J :=
    ⟨List.mem_of_mem_erase,fun h => List.mem_erase_of_ne (Ne.symm e) |>.mpr h⟩
  rw [read_stamp,read_stamp,child,axis_put_other _ _ _ _ e]
  simp [hs,FiberPair.put,show i.val ≠ j.val from fun h => e (Fin.ext h)]

theorem section_common (hp : Common L J c) (hj : J.Nodup) {i : Fin d} (hi : i∈J)
    (z : Fin 3) : Common L (J.erase i) (child c i z) := by
  rintro b hb ⟨x,hx⟩ j hj'
  exact hp _ hb ⟨FiberPair.put x i.val z,by rwa [section_stamp hj hi]⟩ _
    (List.mem_of_mem_erase hj')

theorem section_sum (hj : J.Nodup) {i : Fin d} (hi : i∈J)
    (f : Weight d) (v : Window d) :
    sum3 (fun z => room (J.erase i) f (child v i z)) = room J f v := by
  have e : (names J).Perm (i.val :: names (J.erase i)) :=
    (List.perm_cons_erase hi).map (fun a : Fin d => a.val)
  have hn : i.val ∉ names (J.erase i) := fun h => hj.not_mem_erase ((mem_names i).mp h)
  unfold room
  conv => rhs; rw [FiberPair.weight,FiberPair.census_perm e,←FiberPair.weight,FiberPair.wt_cons _ _ hn]
  simp only [section_stamp hj hi]

theorem render (J : List (Fin d)) (L : List (Box d)) (c : Window d) :
    room J (useAt L J) c = total J (fun i => room J (fun v => 2*live L v i) c) := by
  unfold room useAt
  simp only [←total_scale]
  rw [row_total _ _ (fun x i => 2*live L (stamp J c x) i)]

theorem restore {i : Fin d} (hi : i∈J) (L : List (Box d)) (c : Window d) :
    room J (useAt L J) c =
      room J (fun v => 2*live L v i) c + room J (useAt L (J.erase i)) c := by
  have e (v : Window d) : useAt L J v = 2*live L v i + useAt L (J.erase i) v := by
    rw [useAt,FiberPair.total_perm (List.perm_cons_erase hi),total_cons,Nat.mul_add,useAt]
  simp only [room,e,FiberPair.wt_add]

end Ternary.Skua
