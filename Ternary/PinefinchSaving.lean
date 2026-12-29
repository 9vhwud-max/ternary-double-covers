import Ternary.PinefinchRate

/-! A strict per-vertex saving off degree two in the pure subgraph. -/
namespace Ternary.Pinefinch
open Lower Chart
set_option maxHeartbeats 4530000
set_option maxRecDepth 4536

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
noncomputable def tallyOf (f : Nat → Nat) (L : List (Box d)) :=
  total L fun b => f (Shorelark.degree L b)

theorem sum (L : List (Box d)) :
    tallyOf quote L+tallyOf saving L =
      326*L.length+170*CometInd.edges L+8*tallyOf tri L := by
  unfold tallyOf
  rw [←total_plus]
  simp only [account,total_plus,total_scale,total_const,Shorelark.sum_degree]
  omega

theorem pure (h : CometCore.Twice L) (v : Booby.Pure L) :
    756*CometCore.weight L+2^d*tallyOf saving L ≤
    2^d*(326*L.length+170*CometInd.edges L+8*tallyOf tri L) := by
  have s := Shorelark.pure h v fits
  rw [←sum,Nat.mul_add]
  exact Nat.add_le_add_right s _

theorem no_two (L : List (Box d)) (a : ∀ b∈L, Shorelark.degree L b≠2) :
    tallyOf tri L=0 ∧ 14*L.length≤tallyOf saving L := by
  constructor
  · have t (b) (u : b∈L) : tri (Shorelark.degree L b)=0 := by simp [tri,a b u]
    rw [tallyOf,Sittella.sum_eq t,total_const,Nat.zero_mul]
  rw [←total_const]
  exact total_le L _ _ (fun b u => (separate _ (a b u)).1)

end Ternary.Pinefinch
