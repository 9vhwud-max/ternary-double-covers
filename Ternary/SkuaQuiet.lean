import Ternary.SkuaTable

/-! A reserve is needed only in dimensions one through six on a quiet grid. -/
namespace Ternary.Skua
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
open Heron Pine

theorem no_spill (h : Double L) (hp : Common L J c) (hj : J.Nodup)
    (ht : room J (storm L) c = 0) :
    182 * room J (useAt L J) c ≤ J.length * (81 * room J (countAt L) c + extra J.length) := by
  have he : FiberPair.Valid (names J) (rows J c L) := by
    intro x
    rw [frequency hp]
    have hh : countAt L (stamp J c x)%2=0 := even_units h _
    have hi := row_member (names J) (simple_names hj) (fun y => storm L (stamp J c y))
      (fun a b he => congrArg _ (stamp_eq J c a b he)) x
    change storm L (stamp J c x) ≤ room J (storm L) c at hi
    unfold storm at hi ht
    split at hi <;> omega
  have hm : room J (countAt L) c = 2^(names J).length * (rows J c L).length := by
    rw [←FiberPair.wt_freq _ (simple_names hj),room]
    exact congrArg (FiberPair.weight _) (funext (fun x => (frequency hp x).symm))
  rw [hm]
  apply Nat.le_trans (Nat.mul_le_mul_left 182 (room_lines h hp hj))
  by_cases hn : 0 < (rows J c L).length
  · rw [FiberPair.supportLines_eq he (simple_names hj)]
    have hx := quiet_table (Tilia.spectrum he (simple_names hj) hn)
    simpa only [names,List.length_map] using hx
  have hx : rows J c L = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hs : FiberPair.supportLines (names J) (rows J c L) = 0 := by
    have hz (i : Nat) : FiberPair.occupied (names J) [] i = fun _ => 0 := by
      funext x; simp [FiberPair.occupied,FiberPair.freq]
    simp [hx,FiberPair.supportLines,hz,row_const,total_const]
  simp [hs]

theorem ceiling_count (h : Double L) (J : List (Fin d)) (v : Window d) :
    useAt L J v ≤ J.length * countAt L v := by
  by_cases hf : 2 ≤ countAt L v
  · apply Nat.le_trans (ceiling L J v)
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ hf
  have hz (i : Fin d) : live L v i = 0 := by
    by_cases hx : live L v i = 1
    · exact False.elim (hf (endpoint_nonzero h hx))
    have := live_bit L v i; omega
  simp [useAt,funext hz,total_const]

theorem simple (h : Double L) (J : List (Fin d)) (v : Window d) :
    room J (useAt L J) v ≤ J.length * room J (countAt L) v := by
  rw [room,room,←FiberPair.wt_scale]
  exact row_le _ (fun x => ceiling_count h J _)

end Ternary.Skua
