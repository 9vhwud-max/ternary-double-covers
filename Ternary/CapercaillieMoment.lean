import Ternary.CapercaillieOffer

/-! A cubic inequality within one column. -/
namespace Ternary.Capercaillie
open Lower Chart
set_option maxHeartbeats 5920000
set_option maxRecDepth 5926

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v z : Window d}
open scoped Classical
open Whiteneck
open Violetcap
open Specklewing
open Moorhen Olivewing Bluehood Redcrest Ridgetop Tigerfinch Topaza Grayhood
variable {m : Fin d} {q r : Nat} {a : Ink}

noncomputable def column (L : List (Box d)) (q r : Nat) (a : Ink) (z : Window d) (i : Fin d) :=
  sumI (offer L q r a z i)

noncomputable def penalties (L : List (Box d)) (q r : Nat) (z : Window d) (i : Fin d) :=
  sumI (fun k => sumI (defect L q r z i k))

theorem moment (h : Double L) (q r : Nat) (a : Ink) (z : Window d) (i : Fin d) :
    column L q r a z i ^ 3 ≤
      triples (kept L q r a z i) + 3*column L q r a z i * penalties L q r z i := by
  have t := triple_mono (three_offers h q r a z i)
  simp only [triple_add] at t
  simp only [triples, sumI_mul, axis_mul] at t
  unfold column penalties
  simp only [triples]
  grind

theorem presence (h : Double L) (p : 0 < column L q r a z i) :
    2 ≤ countAt L z := by
  apply Nat.le_of_not_gt
  intro hu
  have f (k : Fin d) : offer L q r a z i k=0 := by
    apply Nat.eq_zero_of_not_pos
    intro g
    exact Nat.not_le_of_gt hu (nonempty h (lit g).ray.end_tick)
  simp only [column,funext f,sumI_zero] at p
  exact Nat.lt_irrefl _ p

end Ternary.Capercaillie
