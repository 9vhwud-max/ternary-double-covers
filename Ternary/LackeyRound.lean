import Ternary.YellowwingEnvelope

/-! Integral cutoffs and the uniform factor twenty. -/
namespace Ternary.Lackey
open Lower Chart
set_option maxHeartbeats 5850000
set_option maxRecDepth 5856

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
open Cloudfinch
open Bluecap
open Tigerfinch
open Grayhood
open Tangara
open Topknot
open Yellowwing

/-- Round twice, always upwards except at the initial scale. -/
def midCut (t : Nat) := (9*t+7)/8
def mainCut (t : Nat) := (11*midCut t+7)/8

theorem cuts (t : Nat) : 9*t ≤ 8*midCut t ∧
    11*midCut t ≤ 8*mainCut t ∧ 64*(mainCut t+2) ≤ 99*t+261 := by
  unfold mainCut midCut
  omega

theorem scale {d W M t : Nat} (hm : 0<M) (hs : 128*M ≤ W)
    (hu : t*M ≤ 6*W) (hp : 20*W ≤ (d+80)*M) :
    128*((mainCut t+2)*M) ≤ 1193*W ∧ 2*(mainCut t+2) ≤ d ∧ 2400 ≤ d := by
  have z := Nat.mul_le_mul_right M (cuts t).2.2
  rw [Nat.mul_assoc,Nat.add_mul (99*t),Nat.mul_assoc 99] at z
  rw [Nat.add_mul] at hp
  have g : 128*((mainCut t+2)*M) ≤ 1193*W := by omega
  refine ⟨g, Nat.le_of_mul_le_mul_right ?_ hm, Nat.le_of_mul_le_mul_right ?_ hm⟩
  · rw [Nat.mul_assoc]; omega
  omega

theorem dual_floor (h : Double L) {t : Nat} (hs : 128*mass L ≤ 4^d)
    (hu : t*mass L ≤ 6*4^d) (hl : 6*4^d ≤ (t+1)*mass L) :
    106*d*(4^d)^3 ≤ (mass L)^2 * exposure L (mainCut t) := by
  exact full_scale hs hu hl (requests_total h)
    (dual_cut h (cuts t).1 (cuts t).2.1)

theorem twenty_units (h : Double L) : 20*4^d ≤ (d+80)*mass L := by
  have t := Nat.mul_le_mul_left (2^d) (Shrike.main_bound h)
  rw [show mass L=2^d*L.length from pure_count L,
    show 4^d=2^d*2^d by rw [←Nat.mul_pow]]
  grind

end Ternary.Lackey
