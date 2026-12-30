import Ternary.TopazaSquare

/-! All nonzero piles share an occupied centre. -/
namespace Ternary.Topaza
open Lower Chart
set_option maxHeartbeats 5770000
set_option maxRecDepth 5776

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v z : Window d}
open scoped Classical
open Whiteneck
open Violetcap
open Specklewing
variable {f : Weight d} {R : Nat}
open Whiskerwing

noncomputable def pile (L : List (Box d)) (f : Weight d) (p : PairSite d) :=
  sumI (fun k => coin L f p.1 p.2.1 k p.2.2)

theorem pile_hit (L : List (Box d)) (f : Weight d) (p : PairSite d)
    (hp : 0 < pile L f p) : 2 ≤ countAt L p.2.2 := by
  apply Classical.byContradiction
  intro hn
  have he (k : Fin d) : coin L f p.1 p.2.1 k p.2.2=0 := by
    apply Nat.eq_zero_of_not_pos
    intro ht
    exact hn (Nat.le_of_eq (pin_of_payment ht).2.symm)
  simp only [pile,he,sumI_zero] at hp
  omega

theorem pile_sum (L : List (Box d)) (f : Weight d) : doubleSum (pile L f)=flux L f := by
  unfold doubleSum pile flux triples payment
  apply axis_eq; intro i
  apply axis_eq; intro j
  exact tally_axes (fun z k => coin L f i j k z)

theorem pile_square (L : List (Box d)) (f : Weight d) :
    doubleSum (fun p => (pile L f p)^2)=quads (pairs L f) := by
  unfold doubleSum pile quads triples pairs
  apply axis_eq; intro i
  apply axis_eq; intro j
  have e (z : Window d) : (sumI (fun k => coin L f i j k z))^2 =
      sumI (fun k => sumI (fun l => coin L f i j k z * coin L f i j l z)) := by
    simp only [Nat.pow_two,sumI_mul,axis_mul]
  simp only [e,tally_axes]

theorem flux_bound (h : Double L) (hf : ∀ x, f x * degree L x ≤ R*d) :
    2*(flux L f)^2 ≤ d^2*mass L*(50*R*d^4*mass L + 256*d^6*haze L) := by
  have s := (dwells d).support (pile L f) (fun p => countAt L p.2.2) 2 (pile_hit L f)
  change 2*(doubleSum (pile L f))^2 ≤
    doubleSum (fun p => countAt L p.2.2) * doubleSum (fun p => (pile L f p)^2) at s
  have e : doubleSum (d:=d) (fun p => countAt L p.2.2)=d^2*mass L := by
    simp only [doubleSum,Brant.mass,axes_const,Nat.pow_two,Nat.mul_assoc]
  rw [pile_sum,e,pile_square] at s
  exact Nat.le_trans s (Nat.mul_le_mul_left _ (second h hf))

end Ternary.Topaza
