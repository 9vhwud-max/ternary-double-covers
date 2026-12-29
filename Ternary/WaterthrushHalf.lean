import Ternary.WaterthrushDelete

/-! Local cost at most half the degree gives an average-degree 26/5 criterion. -/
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
def Efficient (L : List (Box d)) :=
  ∀ (b : Box d) (A : List (Box d)), L.Perm (b::A) → 2*costOf b A ≤ 2^d*total A (adj b)

theorem index (L : List (Box d)) :
    total L (fun b => total L (adj b)) =
      total L (fun b => adj b b)+2*CometInd.edges L := by
  have t := Tuftedduck.aggregate L adj
  have f (b c : Box d) : adj b c+adj c b=2*adj b c := by rw [reverse_adj c b];omega
  simp only [f,Mangotree.scale] at t
  exact t

theorem half (h : Double L) (a : Efficient L) :
    total L (fixedFee L)≤2^d*CometInd.edges L := by
  have f (b) (m : b∈L) :
      2*fixedFee L b+2^d*adj b b ≤ 2^d*total L (adj b) := by
    have p := List.perm_cons_erase m
    rw [price_eq h p,total_perm p,total_cons,Nat.mul_add]
    have := a _ _ p
    omega
  have s := total_le L _ _ f
  rw [total_plus,total_scale,total_scale,total_scale,index] at s
  rw [Nat.mul_add,Nat.mul_left_comm (2^d) 2] at s
  omega

theorem efficient_bound (h : Double L) (a : Efficient L) :
    24*2^d≤11*L.length+5*CometInd.edges L := by
  have t := Waterthrush.combine h
  have s := half h a
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [Nat.mul_left_comm (2^d) 24,←Nat.mul_pow,show 2*2=4 by decide]
  grind

theorem sufficient (h : Double L) (a : Efficient L)
    (u : 5*CometInd.edges L ≤ 13*L.length) : 2^d≤L.length := by
  have t := efficient_bound h a
  omega

end Ternary.Waterthrush
