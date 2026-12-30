import Ternary.CloudfinchTariff

/-! A normalized lower bound with controlled rounding on both sides. -/
namespace Ternary.Cloudfinch
open Lower Chart
set_option maxHeartbeats 5780000
set_option maxRecDepth 5786

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v z : Window d}
open scoped Classical
open Whiteneck
open Violetcap
open Specklewing
variable {f : Weight d} {R : Nat}
open Whiskerwing
open Topaza

theorem enough (h : Double L) : 6*4^d ≤ (d+3)*mass L := by
  have g (v : Window d) : 2*degree L v ≤ d*countAt L v := by
    by_cases q : degree L v=0
    · simp [q]
    have := Nat.mul_le_mul_left d (supported h v (Nat.pos_of_ne_zero q))
    have := degree_cap L v
    grind
  have a := census_mono 1 1 g
  simp only [census_mul] at a
  have b := requests_total h
  unfold Brant.mass Brant.tally at *
  grind

/-- Only use the inverse-degree weights when the cover is sufficiently small. -/
theorem threshold {d r W M K S : Nat} (hs : 64*M ≤ W)
    (hu : r*M ≤ 5*W) (hl : 5*W ≤ (r+1)*M)
    (hk : 6*W ≤ 3*M+2*K)
    (hc : 24*d*r^2*K ≤ 8*S+9*d*r^3*M) :
    80*d*W^3 ≤ M^2*S := by
  have a : 26*W+9*(r*M) ≤ 24*K := by omega
  have b := Nat.mul_le_mul_left (d*r^2) a
  have e : 26*d*r^2*W ≤ 8*S := by grind
  rw [Nat.add_mul,Nat.one_mul] at hl
  have g : 319*W ≤ 64*(r*M) := by omega
  have g2 := Nat.pow_le_pow_left g 2
  have f := Nat.mul_le_mul_left (26*d*W) g2
  have x := Nat.mul_le_mul_left (4096*M^2) e
  have q : 0 ≤ d*W^3 := Nat.zero_le _
  grind

end Ternary.Cloudfinch
