import Ternary.ShrikeReceipt

/-! The signed tilt and the per-box payment; no rank factor remains. -/
namespace Ternary.Shrike
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)} {b : Box d} {c : Window d}
open Drake (tilt collect spend factor)
def major (d k s : Nat) :=
  60*(2*d+6)^2 + 960*s^2 + 924*k*s + 240*k^2 + 33*k + 45*(2*d+6) + 112*d
def minor (d k s : Nat) :=
  231*k*(2*d+6) + 480*(2*d+6)*s + 180*s

theorem unclipped (k : Nat) (c : Window d) :
    main (tilt c) k + 28800*(45*tilt c+112*d+minor d k (stars c)) ≤
      28800*major d k (stars c) + 6652800*k*tilt c := by
  unfold tilt main major minor
  by_cases h : 4*stars c ≤ 2*d+6
  · have ht := Nat.sub_add_cancel h
    have := congrArg (fun x => x^2) ht
    have := congrArg (k * ·) ht
    have := congrArg (stars c * ·) ht
    grind
  · rw [Nat.sub_eq_zero_of_le (by omega : 2*d+6 ≤ 4*stars c)]
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le (show 2*d+6+1 ≤ 4*stars c by omega)
    have := congrArg (fun x => x^2) hz
    have := congrArg (k * ·) hz
    have := congrArg ((2*d+6) * ·) hz
    have := Nat.zero_le (z*z)
    have := Nat.zero_le (k*z)
    grind

noncomputable def tax (L : List (Box d)) (c : Window d) :=
  3375*(tilt c * quota L c) + 28800*(45*tilt c+112*d)

noncomputable def claim (L : List (Box d)) (b : Box d) (c : Window d) :=
  tax L c + 103680*collect L c b + 882144*(goodN L c + net L b c) +
    28800*minor d (pairs b) (stars c)
def limit (L : List (Box d)) (b : Box d) (c : Window d) :=
  28800*major d (pairs b) (stars c) + 103680*spend L c b

theorem price (h : Double L) (hb : b ∈ units L c) :
    claim L b c + rateCharge L b c ≤
      limit L b c + (1296000*(goodN L c)^2 + 121824*net L b c) := by
  have := receipt (tilt c) h hb
  have := unclipped (pairs b) c
  unfold claim limit tax
  grind

theorem pay (P Q : Nat) (h : Double L) (hb : b ∈ L) :
    walk P Q b (claim L b) ≤ walk P Q b (limit L b) +
      882144*walk P Q b (allSquares b L) + 806400*walk P Q b (spark L b) := by
  have hp := walk_mono P Q b (fun c hc => price h
    (List.mem_filter.mpr ⟨hb,decide_eq_true hc⟩ : b ∈ units L c))
  have he := recovery P Q h hb
  simp only [walk_add,walk_mul] at he hp
  omega

end Ternary.Shrike
