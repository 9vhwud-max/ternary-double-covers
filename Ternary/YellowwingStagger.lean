import Ternary.TopknotFlow

/-! Two thresholds avoid the loss on low-degree lines. -/
namespace Ternary.Yellowwing
open Lower Chart
set_option maxHeartbeats 5840000
set_option maxRecDepth 5846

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

/-- When all siblings have small degree there is no clipping loss. -/
theorem staggered (d a b c : Nat) {s r : Nat} (hr : 11*s ≤ 8*r) :
    stake d s a + stake d s b + stake d s c ≤
      quoteAt d r (max a (max b c)) * (a^2+b^2+c^2) := by
  by_cases e : max a (max b c) ≤ r
  · rw [quoteAt,ite_eq_left e]
    have := stake_small d s a
    have := stake_small d s b
    have := stake_small d s c
    grind
  have q := quote_full (d:=d) (Nat.lt_of_not_ge e)
  have := Nat.mul_le_mul_right (8*(a+b+c)) q
  have := Nat.mul_le_mul_right (d*(a+b+c)) hr
  have := Nat.mul_le_mul_left (quoteAt d r (max a (max b c))) (three_max a b c)
  have := stake_large d s a
  have := stake_large d s b
  have := stake_large d s c
  grind

theorem together {k : Fin d} (f g : Weight d)
    (fz : ∀ x, axis x k=none → f x=0) (gz : ∀ x, axis x k=none → g x=0)
    (h : ∀ x, trio k f x ≤ trio k g x) :
    Brant.tally f ≤ Brant.tally g := by
  have e := by_siblings (k:=k) (fun x => 11*f x) (fun x => 8*g x)
    (fun x he => by simp [fz x he]) (fun x he => by simp [gz x he])
    (fun x => by
      have := h x
      simp only [trio,sum3] at this ⊢
      omega)
  rw [tally_mul,tally_mul] at e
  omega

end Ternary.Yellowwing
