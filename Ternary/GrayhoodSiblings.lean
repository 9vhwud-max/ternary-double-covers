import Ternary.GrayhoodStake

/-! Transferring the local inequality over the three letter children. -/
namespace Ternary.Grayhood
open Lower Chart
set_option maxHeartbeats 5810000
set_option maxRecDepth 5816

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

/-- Only the three letter children enter the lower bound. -/
theorem by_siblings {k : Fin d} (f g : Weight d)
    (fz : ∀ x, axis x k=none → f x=0) (gz : ∀ x, axis x k=none → g x=0)
    (h : ∀ x, 8*trio k f x ≤ 11*trio k g x) :
    8*Brant.tally f ≤ 11*Brant.tally g := by
  have hide (a : Weight d) (az : ∀ x, axis x k=none → a x=0) :
      tailCost k a=a := by
    funext x
    unfold tailCost
    split
    · exact (az x (by assumption)).symm
    rfl
  have hp (x : Window d) : 8*tailCost k (trio k f) x ≤ 11*tailCost k (trio k g) x := by
    unfold tailCost
    split
    · decide
    exact h x
  have t := census_mono 1 1 hp
  rw [census_mul,census_mul] at t
  change 8*Brant.tally (tailCost k (trio k f)) ≤ 11*Brant.tally (tailCost k (trio k g)) at t
  rw [letter_transport,letter_transport,hide f fz,hide g gz] at t
  omega

noncomputable def invested (L : List (Box d)) (r : Nat) (k : Fin d) (x : Window d) :=
  tick L x k * stake d r (degree L x)

noncomputable def share (L : List (Box d)) (r : Nat) (k : Fin d) (x : Window d) :=
  linePrice L r k x * (tick L x k * (degree L x)^2)

theorem sibling_sum (L : List (Box d)) (r : Nat) (k : Fin d) :
    8*Brant.tally (invested L r k) ≤ 11*Brant.tally (share L r k) := by
  apply by_siblings (k:=k)
  · intro x e; simp [invested,tick,e]
  · intro x e; simp [share,tick,e]
  intro x
  have he (a : Ink) : tick L (child x k a) k = ask L (put x k none) k := by
    simp [tick,child,put_twice,axis_put_self]
  have hq (a : Ink) : linePrice L r k (child x k a) = linePrice L r k x :=
    line_fixed L r k x _
  simp only [trio,sum3,invested,share,he,hq]
  simp only [linePrice,crest]
  have hp := three_prices d r (degree L (child x k 0)) (degree L (child x k 1))
      (degree L (child x k 2))
  have ha := Nat.le_trans (sumI_ge (ask L (put x k none)) k) (capacity L _)
  have he : ask L (put x k none) k = 0 ∨ ask L (put x k none) k = 1 := by omega
  rcases he with e|e
  · simp [e]
  rw [e]
  grind

end Ternary.Grayhood
