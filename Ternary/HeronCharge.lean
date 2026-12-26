import Ternary.HeronLines

/-! A dimension-free bill on a light grid and the cost of a heavy exception. -/
namespace Ternary.Heron
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover

open Pine

/-- Heavy windows are counted once each, not once per mark. -/
def storm (L : List (Box d)) (v : Window d) := if 4 ≤ countAt L v then 1 else 0

theorem quiet (h : Double L) (hp : Common L J c) (hj : J.Nodup)
    (ht : ∀ x, countAt L (stamp J c x) < 4) :
    7 * room J (useAt L J) c ≤ 27 * room J (countAt L) c := by
  have he : FiberPair.Valid (names J) (rows J c L) := by
    intro x
    rw [frequency hp]
    have hh : countAt L (stamp J c x)%2=0 := even_units h _
    have := ht x
    omega
  have hm : room J (countAt L) c = 2^(names J).length * (rows J c L).length := by
    rw [←FiberPair.wt_freq _ (simple_names hj),room]
    exact congrArg (FiberPair.weight _) (funext (fun x => (frequency hp x).symm))
  rw [hm]
  have hh := room_lines h hp hj
  by_cases hn : 0 < (rows J c L).length
  · have := Tilia.line_bound he (simple_names hj) hn
    omega
  have hx : rows J c L = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hs : FiberPair.supportLines (names J) (rows J c L) = 0 := by
    have hz (i : Nat) : FiberPair.occupied (names J) [] i = fun _ => 0 := by
      funext x; simp [FiberPair.occupied,FiberPair.freq]
    simp [hx,FiberPair.supportLines,hz,row_const,total_const]
  omega

theorem ceiling (L : List (Box d)) (J : List (Fin d)) (c : Window d) :
    useAt L J c ≤ 2*J.length := by
  have := total_le J (live L c) (fun _ => 1) (fun i _ => live_bit L c i)
  rw [total_const,Nat.one_mul] at this
  unfold useAt
  omega

theorem charge (h : Double L) (hp : Common L J c) (hj : J.Nodup) {r : Nat}
    (hr : J.length ≤ r) :
    7 * room J (useAt L J) c ≤ 27 * room J (countAt L) c +
      (14*r*3^r) * room J (storm L) c := by
  by_cases hex : ∃ x, 4 ≤ countAt L (stamp J c x)
  · obtain ⟨x,hx⟩ := hex
    have hw : 1 ≤ room J (storm L) c := by
      have hi := row_member (names J) (simple_names hj) (fun y => storm L (stamp J c y))
        (fun a b he => congrArg _ (stamp_eq J c a b he)) x
      rw [storm,ite_eq_left hx] at hi
      exact hi
    have ht : room J (useAt L J) c ≤ 2*r*3^r := by
      apply Nat.le_trans (row_le (names J)
        (f:=fun x => useAt L J (stamp J c x)) (g:=fun _ => 2*r)
        (fun x => Nat.le_trans (ceiling L J _) (Nat.mul_le_mul_left 2 hr)))
      rw [row_const]
      have hl : (names J).length ≤ r := by simpa only [names,List.length_map] using hr
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hl)
    have := Nat.mul_le_mul_left (14*r*3^r) hw
    grind
  · have ht := quiet h hp hj (fun x => Nat.lt_of_not_ge (fun g => hex ⟨x,g⟩))
    omega

end Ternary.Heron
