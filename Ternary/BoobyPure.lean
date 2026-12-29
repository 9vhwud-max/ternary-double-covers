import Ternary.BoobyTangent

/-! Bounding the odd support without any between-key edges. -/
namespace Ternary.Booby
open Lower Chart
set_option maxHeartbeats 4490000
set_option maxRecDepth 4496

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
open Tuftedduck
/-- Different components need not have the same key. -/
def Pure (L : List (Box d)) :=
  ∀ b∈L, ∀ c∈L, live b c → key b=key c

theorem no_penalty (a : Pure L) : duos L penalty=0 := by
  have s : Limited L 0 :=
    limit_of_sides (fun b u c v m w => False.elim (one_type (a b u c v m) w))
  have t := sum_limit s
  omega

theorem pure (h : CometCore.Twice L) (a : Pure L) (k : Nat) :
    6*2^k*CometCore.weight L≤2^d*(2^k*(k+2)*L.length+2*CometInd.edges L) := by
  have t := family h k
  rw [no_penalty a,Nat.mul_zero,Nat.add_zero] at t
  exact t

theorem short (h : CometCore.Twice L) (a : Pure L) :
    6*CometCore.weight L≤2^d*(2*L.length+2*CometInd.edges L) ∧
    6*CometCore.weight L≤2^d*(3*L.length+CometInd.edges L) := by
  have t := pure h a 1
  refine ⟨pure h a 0,?_⟩
  grind

theorem eight (h : CometCore.Twice L) (a : Pure L)
    (v : CometInd.edges L≤4*L.length) : CometCore.weight L≤2^d*L.length := by
  have t := pure h a 2
  have := Nat.mul_le_mul_left (2^d) v
  grind

end Ternary.Booby
