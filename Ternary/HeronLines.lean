import Ternary.HeronWeigh

/-! Each live direction fills an entire ternary line in the omission list. -/
namespace Ternary.Heron
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover

open Pine

theorem live_row (h : Double L) (hp : Common L J c)
    {i : Fin d} (hi : i ∈ J) (x : Row) :
    live L (stamp J c x) i ≤
      FiberPair.occupied (names J) (rows J c L) i.val x := by
  by_cases hl : live L (stamp J c x) i=1
  · rw [hl]
    have he (z : Fin 3) : 0 < FiberPair.freq (names J) (rows J c L)
        (FiberPair.put x i.val z) := by
      rw [frequency hp,stamp_change hi]
      obtain ⟨p,u,hs,hz,ho,hv⟩ := parent hl
      rw [←hv,child,child,put_twice]
      have hu : live L (child p i z) i=1 := by simp [live_child L p i hs,hz,ho]
      exact Nat.lt_of_lt_of_le (by decide : 0<2) (endpoint_nonzero h hu)
    simp [FiberPair.occupied,he]
  have := live_bit L (stamp J c x) i
  omega

theorem count_line (A : FiberPair.Ax) (M : FiberPair.Fam) (hd : A.Nodup)
    {i : Nat} (hi : i∈A) :
    FiberPair.weight A (FiberPair.occupied A M i) =
      3 * FiberPair.weight (A.erase i) (FiberPair.occupied A M i) := by
  have he (z : Fin 3) : (fun x => FiberPair.occupied A M i (FiberPair.put x i z)) =
      FiberPair.occupied A M i := by
    funext x
    have ht (a : Fin 3) : FiberPair.put (FiberPair.put x i z) i a = FiberPair.put x i a := by
      funext j; unfold FiberPair.put; split <;> rfl
    simp only [FiberPair.occupied,ht]
  rw [FiberPair.weight,FiberPair.census_perm (FiberPair.bring hi),
    ←FiberPair.weight,FiberPair.wt_cons _ _ hd.not_mem_erase]
  simp only [sum3,he]
  omega

def useAt (L : List (Box d)) (J : List (Fin d)) (v : Window d) :=
  2*total J (live L v)

def room (J : List (Fin d)) (f : Weight d) (v : Window d) :=
  FiberPair.weight (names J) (fun x => f (stamp J v x))

theorem room_lines (h : Double L) (hp : Common L J c) (hj : J.Nodup) :
    room J (useAt L J) c ≤ 6 * FiberPair.supportLines (names J) (rows J c L) := by
  unfold room useAt
  rw [FiberPair.wt_scale,row_total _ _ (fun x => live L (stamp J c x))]
  let f (n : Nat) := FiberPair.weight ((names J).erase n)
    (FiberPair.occupied (names J) (rows J c L) n)
  have he : FiberPair.supportLines (names J) (rows J c L) = total J (fun i => f i.val) := by
    simp only [FiberPair.supportLines,names,f,total,List.map_map,Function.comp_def]
  rw [he,show 6=2*3 from rfl,Nat.mul_assoc,←total_scale _ _ 3]
  apply Nat.mul_le_mul_left
  apply total_le
  intro i hi
  apply Nat.le_trans (row_le _ (live_row h hp hi))
  exact Nat.le_of_eq (count_line _ _ (simple_names hj) ((mem_names i).mpr hi))

end Ternary.Heron
