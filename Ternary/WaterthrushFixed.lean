import Ternary.SilverbillBound

/-! A vertex-local price after using one spare incidence at every unmarked end. -/
namespace Ternary.Waterthrush
open Lower Chart
set_option maxHeartbeats 4280000
set_option maxRecDepth 4286

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {i : Fin d} {v : Fin 3} {u : Cut}
open Skatebird Forktail Stoneturner Saltator
variable {s t : Side}
open Mangotree Turnstone Chart.Step
variable {r : Layout d}
open Crestedlark
variable {k : Nat}
variable {p q : Nat}
open Coppersmith Duskywing
variable {A B : List (Box d)}
open Silverbill
def due (L : List (Box d)) (b : Box d) (x : Window d) :=
  polarity L b x+2*oddHit x b-total L (lit x b)

def fixedFee (L : List (Box d)) (b : Box d) := census 1 1 (due L b)

theorem endpoints (L : List (Box d)) (x : Window d) :
    total L (fun b => total L (lit x b))=Active.count L x+2*duos L (lit x) := by
  have t := Tuftedduck.aggregate L (lit x)
  have f (b c : Box d) : lit x b c+lit x c b=2*lit x b c := by rw [litSwap x c b];omega
  have g (b : Box d) : lit x b b=oddHit x b := by rw [lit,loop];rfl
  simp only [f,g,Mangotree.scale] at t
  exact t

theorem decompose (L : List (Box d)) (x : Window d) :
    Silverbill.row L x ≤ total L (fun b => due L b x)+spare L x := by
  unfold Silverbill.row spare
  split
  · omega
  have v (b : Box d) : polarity L b x+2*oddHit x b ≤
      due L b x+total L (lit x b) := by unfold due;omega
  have t := total_le L _ _ (fun b _ => v b)
  rw [total_plus,total_plus,total_scale,endpoints] at t
  unfold Active.count at *
  omega

theorem base (h : Double L) :
    6*4^d≤3*(2^d*L.length)+total L (fixedFee L)+census 1 1 (spare L) := by
  have a := parity_bound h
  have t := census_mono 1 1 (decompose L)
  rw [census_add,census_total 1 1 L (fun x b => due L b x)] at t
  change _ ≤ total L (fixedFee L)+census 1 1 (spare L) at t
  omega

theorem combine (h : Double L) :
    24*4^d≤2^d*(11*L.length+4*CometInd.edges L)+total L (fixedFee L) := by
  have a := base h
  have t := spare_budget h
  grind

end Ternary.Waterthrush
