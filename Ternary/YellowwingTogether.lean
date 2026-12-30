import Ternary.YellowwingStagger

/-! No factor of eight elevenths outside the cutoff. -/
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

theorem twin (L : List (Box d)) (k : Fin d) {s r : Nat} (hr : 11*s ≤ 8*r) :
    Brant.tally (invested L s k) ≤ Brant.tally (share L r k) := by
  apply together (k:=k)
  · intro x e; simp [invested,tick,e]
  · intro x e; simp [share,tick,e]
  intro x
  have he (a : Ink) : tick L (child x k a) k = ask L (put x k none) k := by
    simp [tick,child,put_twice,axis_put_self]
  have hq (a : Ink) : linePrice L r k (child x k a) = linePrice L r k x :=
    line_fixed L r k x _
  simp only [trio,sum3,invested,share,he,hq]
  simp only [linePrice,crest]
  have hp := staggered d (degree L (child x k 0)) (degree L (child x k 1))
      (degree L (child x k 2)) hr
  have ha := Nat.le_trans (sumI_ge (ask L (put x k none)) k) (capacity L _)
  have he : ask L (put x k none) k = 0 ∨ ask L (put x k none) k = 1 := by omega
  rcases he with e|e
  · simp [e]
  rw [e]
  grind

theorem preserved (L : List (Box d)) {s r : Nat} (hr : 11*s ≤ 8*r) :
    pledged L s ≤ exposure L r := by
  have t := sumI_mono (fun k => twin L k hr)
  rw [←tally_axes (fun x k => invested L s k x),
      ←tally_axes (fun x k => share L r k x)] at t
  simp only [invested,axis_mul] at t
  exact t

end Ternary.Yellowwing
