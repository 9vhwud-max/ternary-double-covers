import Ternary.HeronSweep

/-! A panel price with a penalty only for actual heavy windows. -/
namespace Ternary.Heron
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover

open Pine

theorem room_gate (f : Weight d) (hj : J ⊆ I) (c v : Window d) :
    room J (fun w => gate I c w*f w) v = gate I c v*room J f v := by
  have hs (x : Row) : gate I c (stamp J v x) = gate I c v :=
    gate_invariant ((stamp_shares J v x).restrict hj) _
  simp only [room,hs,FiberPair.wt_scale]

theorem room_total {f : Weight d} (hj : J ⊆ I) (hn : J.Nodup)
    (hs : ∀ v, shares I c v → ∀ i∈J, axis v i=none → f v=0) :
    panel 1 1 I c (room J f) = 4^J.length * panel 1 1 I c f := by
  have hh : NoStar J (fun w => gate I c w*f w) := by
    intro v i hi he
    by_cases g : shares I c v
    · simp [hs v g i hi he]
    · simp [gate,g]
  unfold panel
  simp only [←room_gate f hj]
  rw [room_eq hn hh,uniform_sweep]

theorem on_clean (h : Double L) {v : Window d} (hv : shares I c v)
    {i : Fin d} (hi : i∈core L I c) (he : axis v i=none) :
    countAt L v=0 ∧ storm L v=0 ∧ useAt L (core L I c) v=0 := by
  have hn : countAt L v = 0 := by
    unfold countAt
    rw [((core_iff L I c i).mp hi).2 _ hv he]
    rfl
  have hz (j : Fin d) : live L v j=0 := by
    by_cases hx : live L v j=1
    · have := endpoint_nonzero h hx
      omega
    have := live_bit L v j; omega
  simp [hn,storm,useAt,funext hz,total_const]

theorem club (h : Double L) (hn : I.Nodup) (c : Window d) :
    7*panel 1 1 I c (meter L I) ≤
      27*panel 1 1 I c (countAt L) +
      (14*I.length*3^I.length)*panel 1 1 I c (storm L) := by
  have hj := core_sub L I c
  have he := core_nodup L hn c
  have hr : (core L I c).length ≤ I.length := by
    unfold core
    exact List.length_filter_le _ _
  have ht := panel_le 1 1 I c
    (fun v hv => charge h (from_panel (all_pair L I c) hj hv) he hr)
  have hu : panel 1 1 I c (useAt L (core L I c)) = panel 1 1 I c (meter L I) := by
    unfold panel
    apply congrArg
    funext v
    by_cases hv : shares I c v
    · rw [meter,core_eq L hv,useAt]
    · simp [gate,hv]
  rw [panel_mul,panel_plus,panel_mul,panel_mul,
    room_total hj he (fun _ hv _ hi eq => (on_clean h hv hi eq).2.2),
    room_total hj he (fun _ hv _ hi eq => (on_clean h hv hi eq).1),
    room_total hj he (fun _ hv _ hi eq => (on_clean h hv hi eq).2.1),hu] at ht
  apply Nat.le_of_mul_le_mul_left _ (show 0<4^(core L I c).length from Nat.pow_pos (by decide))
  grind

theorem capped_meter (h : Double L) (hn : I.Nodup) :
    7*census 1 1 (meter L I) ≤
      27*census 1 1 (countAt L) + (14*I.length*3^I.length)*census 1 1 (storm L) := by
  have ht := census_mono 1 1 (club h hn)
  simp only [census_mul,census_add,panels 1 1 hn] at ht
  apply Nat.le_of_mul_le_mul_left _ (show 0<4^I.length from Nat.pow_pos (by decide))
  grind

end Ternary.Heron
