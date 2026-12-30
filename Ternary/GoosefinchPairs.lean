import Ternary.GoosefinchDepth

/-! A two-index budget at the sources. -/
namespace Ternary.Goosefinch
open Lower Chart
set_option maxHeartbeats 5940000
set_option maxRecDepth 5946

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v z : Window d}
open scoped Classical
open Whiteneck
open Violetcap
open Specklewing
open Moorhen Olivewing Bluehood Redcrest Ridgetop Tigerfinch Topaza Grayhood
variable {m : Fin d} {q r : Nat} {a : Ink}
open Capercaillie
open Screamer

noncomputable def scratches (L : List (Box d)) :=
  Brant.tally (fun x => sumI (fun i => rowLoss L i x))

theorem bill_one (h : Double L) (j : Fin d) :
    sumI (fun i => Brant.tally (bill L [j] i)) ≤ 3*mass L := by
  have u : 2*sumI (fun i => Brant.tally (bill L [j] i)) ≤ 6*mass L := bill_bound h [j]
  omega

theorem bill_over_pairs (h : Double L) :
    sumI (fun j => sumI (fun i => Brant.tally (bill L [j] i))) ≤ d*(3*mass L) := by
  simpa only [axes_const] using sumI_mono (bill_one h)

theorem scratch_bound (h : Double L) :
    scratches L ≤ 7*d*mass L + 16*d^2*haze L := by
  have w (i j : Fin d) :
      Brant.tally (sweep [i,j] (storm L)) = 16*haze L := uniform_sweep ..
  unfold scratches rowLoss blemish
  simp only [tally_axes,tally_add,tally_mul,w,sumI_add,axis_mul,sumI_delta,Nat.one_mul,axes_const]
  rw [across (fun i j => Brant.tally (bill L [j] i))]
  have := bill_over_pairs h
  grind

end Ternary.Goosefinch
