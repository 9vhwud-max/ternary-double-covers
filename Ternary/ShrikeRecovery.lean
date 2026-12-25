import Ternary.ShrikeTurns

/-! Incorporate the exposure budget and cancel the common rank before moving between boxes. -/
namespace Ternary.Shrike
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)} {b : Box d} {c : Window d}
open Check (turns energy)
open PineTest (dark)

theorem bridge (h : Double L) (hb : b ∈ units L c) :
    27*(goodN L c*turns b L c) ≤
      18*pairs b*light L b c + pairs b*(pairs b*(3*goodN L c-2*pairs b)) := by
  by_cases he : (units L c).length=2
  · rw [light,ite_eq_left he]
    have hx := cap hb
    have hg := pair_allowance L c b hb
    rw [count_sum] at hg
    rcases Nat.le_total (3*goodN L c) (2*pairs b) with ha|ha
    · have := Nat.mul_le_mul_right (9*turns b L c) ha
      grind
    have hp : 3*(pairs b-goodN L c) ≤ pairs b := by omega
    have hn := Nat.mul_le_mul hp hp
    have hu : 9*turns b L c ≤ pairs b*pairs b := by grind
    have := Nat.mul_le_mul_left (3*goodN L c-2*pairs b) hu
    have := congrArg (fun r => r*turns b L c) (Nat.sub_add_cancel ha)
    grind
  have hz (i : Fin d) : good L c i = 0 := by
    have := good_bit L c i
    by_cases hg : good L c i=1
    · exact (he (Square.good_shape (Square.good_prod h c i hg)).1).elim
    omega
  rw [goodN,funext hz,sumI_zero]; simp

noncomputable def rateCharge (L : List (Box d)) (b : Box d) (c : Window d) :=
  770688*(pairs b*goodN L c) + 1612800*free L c*(pairs b-goodN L c) +
    44800*pairs b*(3*goodN L c-2*pairs b)

/-- First cancel the rank on the marked windows of a fixed box. -/
theorem recovery (P Q : Nat) (h : Double L) (hb : b ∈ L) :
    walk P Q b (fun c => 1296000*(goodN L c)^2 + 121824*net L b c) ≤
      walk P Q b (fun c => rateCharge L b c + 882144*allSquares b L c + 806400*spark L b c) := by
  by_cases hz : pairs b=0
  · apply walk_mono; intro c hc
    have hu : b ∈ units L c := List.mem_filter.mpr ⟨hb,decide_eq_true hc⟩
    have ht := pair_allowance L c b hu
    rw [count_sum] at ht
    have hn := (bills h c b hu).2
    rw [show excluded L c b=0 by omega] at hn
    rw [show goodN L c = 0 by omega,show net L b c=0 by omega]
    exact Nat.zero_le _
  have hm := turns_paid P Q h hb
  have he := energy b L P Q hb
  have hc := walk_mono P Q b (fun c hv =>
    bridge h (List.mem_filter.mpr ⟨hb,decide_eq_true hv⟩ : b ∈ units L c))
  have hr := walk_mono P Q b (fun c hv =>
    (bills h c b (List.mem_filter.mpr ⟨hb,decide_eq_true hv⟩ : b ∈ units L c)).1)
  have ht := Nat.mul_le_mul_left (pairs b) hm
  have hn := Nat.mul_le_mul_left (pairs b) hr
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hz)
  simp only [rateCharge,walk_add,walk_mul,Nat.mul_assoc] at ht hn hc he ⊢
  grind

end Ternary.Shrike
