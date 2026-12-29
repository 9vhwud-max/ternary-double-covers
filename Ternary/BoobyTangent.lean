import Ternary.BoobyNet

/-! All integer tangents for the directed depths of intersection cells. -/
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
theorem dyadic (k r : Nat) : 2^k*(r+1)≤2^k*k+2^r := by
  by_cases v : r<k
  · exact Nat.le_trans (Nat.mul_le_mul_left (2^k) (show r+1≤k from v)) (Nat.le_add_right _ _)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt v)
  have t : j+1≤2^j := by
    induction j with
    | zero => decide
    | succ j ih => rw [Nat.pow_succ];omega
  rw [Nat.add_assoc,Nat.mul_add,Nat.pow_add]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ t) _

theorem arc (k : Nat) (b c : Box d) :
    2^k*(Saltator.depth b c*headcount b c+headcount b c)≤
      2^k*k*headcount b c+2^d*adj b c := by
  have t := Nat.mul_le_mul_right (headcount b c) (dyadic k (Saltator.depth b c))
  rwa [Nat.mul_assoc,Nat.add_mul,Nat.one_mul,Nat.add_mul,incident_eq] at t

theorem edge (k : Nat) (b c : Box d) :
    2^k*(entropy b c+ends b c)≤2^k*k*ends b c+2*(2^d*adj b c) := by
  have e := Nat.add_le_add (arc k b c) (arc k c b)
  rw [reverse_adj c b,← Nat.mul_add, Nat.add_add_add_comm, Nat.add_add_add_comm
    (2^k*k*headcount b c),← Nat.mul_add,← Nat.two_mul] at e
  exact e

theorem tangent (h : CometCore.Twice L) (k : Nat) :
    2^k*(duos L entropy+2^d*L.length)≤2^k*k*(2^d*L.length)+2*(2^d*CometInd.edges L) := by
  have v := Pinkfoot.duo_le (L:=L) (fun b _ c _ => edge k b c)
  rw [Mangotree.scale,Sandgrouse.pair_add,Sandgrouse.pair_add,
      Mangotree.scale,Mangotree.scale,Mangotree.scale] at v
  have a := Scaup.accounting h (fun _ => 1)
  unfold Scaup.contribution at a
  simp only [Nat.one_mul,total_const] at a
  change duos L ends=2^d*L.length at a
  rw [a] at v
  exact v

theorem family (h : CometCore.Twice L) (k : Nat) :
    6*2^k*CometCore.weight L≤
      2^d*(2^k*(k+2)*L.length+2*CometInd.edges L)+2^k*duos L penalty := by
  have g := Nat.mul_le_mul_left (2^k) (weighted h)
  have := tangent h k
  grind

end Ternary.Booby
