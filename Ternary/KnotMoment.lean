import Ternary.KnotPairs

/-! A cutoff inequality involving just the first two degree moments. -/
namespace Ternary.Knot
open Lower Chart
set_option maxHeartbeats 4360000
set_option maxRecDepth 4366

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
open Waterthrush
variable {I : List (Fin d)}
open Silverwing
variable {C : List (Box d)}
open Owlfinch
open Seagull
open Beardedreedling
open Smew
open Snowfinch
theorem second (L : List (Box d)) (k : Nat) :
    2*far k L+2*CometInd.edges L≤moment L := by
  have f (b : Box d) : 2*duos (L.erase b) (badPair k b)+deg L b ≤ deg L b*deg L b := by
    have := pairs b (L.erase b)
    have := all_pairs k b (L.erase b)
    unfold deg
    omega
  have t := total_le L _ _ (fun b _ => f b)
  rw [total_plus,total_scale,hand] at t
  exact t

theorem upper (a : Swamphen.MaxDegree L k) :
    moment L ≤ k*(2*CometInd.edges L) := by
  rw [←hand,←total_scale]
  exact total_le L _ _ (fun b m => Nat.mul_le_mul_right (deg L b)
    (a _ _ (List.perm_cons_erase m)))

theorem moment_bound (h : Double L) (k : Nat) :
    2^(k+2)*((12+18*k)*2^d)+2*CometInd.edges L ≤
      2^(k+2)*((8+8*k)*L.length+(1+4*k)*CometInd.edges L)+moment L := by
  have s := scaled h k
  have t := second L k
  rw [Nat.pow_succ _ (k+1)]
  grind

theorem test (h : Double L) (k : Nat)
    (v : 2^(k+2)*((1+4*k)*CometInd.edges L)+moment L ≤
      2^(k+2)*((4+10*k)*L.length)+2*CometInd.edges L) : 2^d≤L.length := by
  apply Snowfinch.sufficient h k
  have t := second L k
  rw [Nat.pow_succ _ (k+1)] at v
  grind

end Ternary.Knot
