import Ternary.RedshankFees

/-! Track each exemption for a closed small class and retain the degree-five surplus. -/
namespace Ternary.Heronbill
open Lower Chart
set_option maxHeartbeats 4420000
set_option maxRecDepth 4426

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
def tariff (r n : Nat) := r-n

noncomputable def exempt (r : Nat) (L : List (Box d)) (b : Box d) :=
  if OpenClass L b then 0 else tariff r (Pochard.size L b)

noncomputable def exemptions (r : Nat) (L : List (Box d)) :=
  total L (exempt r L)

theorem owe (r : Nat) (L : List (Box d)) :
    r*L.length ≤ total L (Pochard.size L)+total L (Pochard.cost L (tariff r))+
        exemptions r L := by
  rw [exemptions,←total_plus,←total_plus,←total_const]
  apply total_le
  intro b _
  unfold Pochard.cost exempt tariff
  split <;> omega

theorem ceiling (h : CometCore.Twice L) {r : Nat} (t : Redshank.Fits (tariff r) k) :
    2^d*(r*L.length) ≤
      2^d*(L.length+2*CometInd.edges L+exemptions r L)+k*total L (runoff L) := by
  have a := Nat.mul_le_mul_left (2^d) (owe r L)
  rw [Nat.mul_add,Nat.mul_add] at a
  have s := class_bill h t
  rw [←edge_sum,Nat.mul_add,Nat.mul_add]
  omega

theorem actual (h : Double L) :
    27*4^d+total L (runoff L)+6*DawnCut.pairsSaved L+
      3*census 1 1 (Flowerpiercer.surplus L) ≤
      3*(2^d*(2*CometInd.edges L+4*L.length)) := by
  have g := Flowerpiercer.global_bound h
  have a := leakage L
  rw [unevenTotal h] at a
  omega

end Ternary.Heronbill
