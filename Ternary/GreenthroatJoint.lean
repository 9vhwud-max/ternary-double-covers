import Ternary.GreenthroatOpen

/-! Partial support with shared-side information, or with connected graph. -/
namespace Ternary.Greenthroat
open Lower Chart
set_option maxHeartbeats 4500000
set_option maxRecDepth 4506

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola Forktail Stoneturner Saltator Frogmouth
variable {d : Nat} {x y : Window d} {a b c : Box d} {L A B : List (Box d)}
variable {s t : Side} {u : Cut} {k : Nat}
open Chart.Step Mangotree Duskywing Coppersmith Crestedlark Turnstone
open Redhead
open Velvetwing
open Mountainjay
open Pochard
open Redshank
open Heronbill
variable {M : List (Box d)}
open Sandgrouse
theorem interpolate (h : CometCore.Twice L) (a : Limited L k) (j : Nat) :
    (6+9*k)*2^j*CometCore.weight L+2^j*k*residual L≤
      2^d*(2^j*(j+2+4*k)*L.length+(2+2*2^j*k)*CometInd.edges L) := by
  have s := Nat.mul_le_mul_left (2^j*k) (actual h)
  have v := Nat.mul_le_mul_left (2^j) (sum_limit a)
  have t := Booby.family h j
  grind

theorem connected_support (h : CometCore.Twice L) (g : JoinedGraph L)
    (a : 17*CometInd.edges L≤43*L.length) : CometCore.weight L≤2^d*L.length := by
  by_cases v : AllOpen L
  · exact open_degree h v a
  exact Booby.eight h (fun b u c w _ => one_key g v b u c w) (by omega)

theorem even_support (h : CometCore.Twice L) (x : Window d) (z : CometCore.bit L x=0) :
    duos L (lit x) + count L x ≤ Sandgrouse.reserve L x := by
  have := vertices_at h x
  unfold Sandgrouse.reserve
  omega

end Ternary.Greenthroat
