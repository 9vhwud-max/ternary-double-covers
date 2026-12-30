import Ternary.TigerfinchReserve

/-! Moving a payment through resampling, including repeated axes. -/
namespace Ternary.Tigerfinch
open Lower Chart
set_option maxHeartbeats 5800000
set_option maxRecDepth 5806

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

theorem price_shift (L : List (Box d)) (r : Nat) (k : Fin d) (f : Weight d) :
    Brant.tally (fun x => linePrice L r k x * inflate k f x) =
    4*Brant.tally (fun x => linePrice L r k x * f x) := by
  have he : (fun x => linePrice L r k x * inflate k f x) =
      inflate k (fun x => linePrice L r k x * f x) := by
    funext x
    simp only [inflate,child,sum3,line_fixed,Nat.mul_add]
  rw [he]
  exact uniform_step k _

/-- At each exceptional site, first sum over the last resampled axis. -/
theorem panel_budget (hd : 1≤d) (L : List (Box d)) (r : Nat) (f : Weight d) :
    sumI (fun k => Brant.tally (fun x => linePrice L r k x * inflate k f x)) ≤
      4*((r+2)*d*Brant.tally f) := by
  simp only [price_shift,sumI_mul]
  apply Nat.mul_le_mul_left
  rw [←tally_axes (fun x k => linePrice L r k x*f x),←tally_mul]
  apply census_mono
  intro x
  rw [axis_mul]
  exact Nat.mul_le_mul_right _ (line_budget hd L r x)

theorem wet_triple (hd : 1≤d) (L : List (Box d)) (r : Nat) :
    triples (fun i j k => Brant.tally (fun x => linePrice L r k x * rain L i j k x)) ≤
      64*(r+2)*d^3*haze L := by
  have t (i j : Fin d) :
      sumI (fun k => Brant.tally (fun x => linePrice L r k x * rain L i j k x)) ≤
        4*((r+2)*d*(16*haze L)) := by
    have := panel_budget hd L r (sweep [i,j] (storm L))
    rw [show Brant.tally (sweep [i,j] (storm L))=16*haze L from uniform_sweep ..] at this
    exact this
  have he := sumI_mono (fun i => sumI_mono (t i))
  simp only [axes_const] at he
  unfold triples
  grind

theorem wet_quad (hd : 1≤d) (L : List (Box d)) (r : Nat) :
    quads (fun i j k l => Brant.tally (fun x => linePrice L r l x * shower L i j k l x)) ≤
      256*(r+2)*d^4*haze L := by
  have t (i j k : Fin d) :
      sumI (fun l => Brant.tally (fun x => linePrice L r l x * shower L i j k l x)) ≤
        4*((r+2)*d*(64*haze L)) := by
    have := panel_budget hd L r (rain L i j k)
    rw [rain_count] at this
    exact this
  have he := triple_mono t
  rw [triple_size] at he
  unfold quads triples
  unfold triples at he
  grind

end Ternary.Tigerfinch
