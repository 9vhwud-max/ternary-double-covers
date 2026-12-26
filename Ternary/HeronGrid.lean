import Ternary.PloverBound
import Ternary.TiliaBound

/-! Ternary letter grids inside a fixed panel. -/
namespace Ternary.Heron
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover

abbrev Row := FiberPair.W

def names (J : List (Fin d)) : FiberPair.Ax := J.map (fun i => i.val)

theorem mem_names (i : Fin d) : i.val ∈ names J ↔ i ∈ J := by
  simp only [names,List.mem_map]
  constructor
  · rintro ⟨j,hj,e⟩
    exact (Fin.ext e : j = i) ▸ hj
  · intro hi
    exact ⟨i,hi,rfl⟩

theorem simple_names (hj : J.Nodup) : (names J).Nodup := by
  induction J with
  | nil => exact .nil
  | cons i l ih =>
    have hp := List.nodup_cons.mp hj
    exact List.nodup_cons.mpr ⟨fun h => hp.1 ((mem_names i).mp h),ih hp.2⟩

def stamp : List (Fin d) → Window d → Row → Window d
  | [], v, _ => v
  | i::l, v, x => child (stamp l v x) i (x i.val)

theorem read_stamp (J : List (Fin d)) (v : Window d) (x : Row) (i : Fin d) :
    axis (stamp J v x) i = if i∈J then some (x i.val) else axis v i := by
  induction J with
  | nil => simp [stamp]
  | cons j l ih =>
    by_cases e : j=i
    · subst j
      simp [stamp,child,axis_put_self]
    simp only [stamp,child,axis_put_other _ _ _ _ e,ih,List.mem_cons,Ne.symm e,
      false_or]

theorem stamp_shares (J : List (Fin d)) (v : Window d) (x : Row) :
    shares J v (stamp J v x) := fun i hi => by rw [read_stamp,ite_eq_right hi]

theorem stamp_change {i : Fin d} (hi : i∈J) (v : Window d) (x : Row) (a : Fin 3) :
    stamp J v (FiberPair.put x i.val a) = child (stamp J v x) i a := by
  apply shares.fixed -- outside the empty list every coordinate is tested
  intro j _
  by_cases e : i=j
  · subst j
    simp [child,axis_put_self,read_stamp,hi,FiberPair.put]
  rw [child,axis_put_other _ _ _ _ e,read_stamp,read_stamp]
  simp [FiberPair.put,show i.val ≠ j.val from fun h => e (Fin.ext h)]

theorem carry_mark {v : Window d} (hv : shares J c v) (h : vol c b = 1)
    (ok : ∀ i ∈ J, overlap (axis v i) (axis b i)=1) : vol v b = 1 := by
  induction J generalizing c with
  | nil => rwa [hv.fixed]
  | cons i l ih =>
    obtain ⟨n,hn,hs⟩ := factor c b i
    rw [vol_compatible h i,Nat.one_mul] at hn
    have hp : shares l (put c i (axis v i)) v := by
      intro j hj
      by_cases e : i=j
      · subst i
        rw [axis_put_self]
      rw [axis_put_other _ _ _ _ e]
      exact hv j (by simp [hj,Ne.symm e])
    apply ih hp _ (fun j hj => ok j (List.mem_cons_of_mem _ hj))
    rw [hs,ok i List.mem_cons_self,Nat.one_mul,←hn,h]

end Ternary.Heron
