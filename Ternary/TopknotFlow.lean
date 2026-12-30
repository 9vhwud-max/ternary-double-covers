import Ternary.TopknotCross

/-! The second moment for clipped payments. -/
namespace Ternary.Topknot
open Lower Chart
set_option maxHeartbeats 5830000
set_option maxRecDepth 5836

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

noncomputable def stacked (L : List (Box d)) (r : Nat) (p : PairSite d) :=
  sumI (fun k => clipped L r p.1 p.2.1 k p.2.2)

theorem stacked_hit (L : List (Box d)) (r : Nat) (p : PairSite d)
    (hp : 0 < stacked L r p) : 2 ≤ countAt L p.2.2 := by
  apply Classical.byContradiction
  intro hn
  have he (k : Fin d) : clipped L r p.1 p.2.1 k p.2.2=0 := by
    apply Nat.eq_zero_of_not_pos
    intro ht
    exact hn (Nat.le_of_eq (clip_hit ht).2.symm)
  simp only [stacked,he,sumI_zero] at hp
  omega

theorem stacked_sum (L : List (Box d)) (r : Nat) : doubleSum (stacked L r)=flow L r := by
  unfold doubleSum stacked flow triples Tangara.paid
  apply axis_eq; intro i
  apply axis_eq; intro j
  exact tally_axes (fun z k => clipped L r i j k z)

theorem stacked_square (L : List (Box d)) (r : Nat) :
    doubleSum (fun p => (stacked L r p)^2)=quads (cross L r) := by
  unfold doubleSum stacked quads triples cross
  apply axis_eq; intro i
  apply axis_eq; intro j
  have e (z : Window d) : (sumI (fun k => clipped L r i j k z))^2 =
      sumI (fun k => sumI (fun l => clipped L r i j k z * clipped L r i j l z)) := by
    simp only [Nat.pow_two,sumI_mul,axis_mul]
  simp only [e,tally_axes]

theorem flow_bound (h : Double L) (hd : 1≤d) (r : Nat) :
    2*(flow L r)^2 ≤ d^2*mass L*(50*(r+1)*d^4*mass L + 256*(r+2)*d^5*haze L) := by
  have s := (dwells d).support (stacked L r) (fun p => countAt L p.2.2) 2 (stacked_hit L r)
  change 2*(doubleSum (stacked L r))^2 ≤
    doubleSum (fun p => countAt L p.2.2) * doubleSum (fun p => (stacked L r p)^2) at s
  have e : doubleSum (d:=d) (fun p => countAt L p.2.2)=d^2*mass L := by
    simp only [doubleSum,Brant.mass,axes_const,Nat.pow_two,Nat.mul_assoc]
  rw [stacked_sum,e,stacked_square] at s
  exact Nat.le_trans s (Nat.mul_le_mul_left _ (cross_total h hd r))

end Ternary.Topknot
