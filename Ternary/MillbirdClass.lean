import Ternary.MillbirdTandem

/-! Use whole-key capacity to fund the class-size part of the tariff. -/
namespace Ternary.Millbird
open Lower Chart
set_option maxHeartbeats 4660000
set_option maxRecDepth 4666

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
open Quailthrush
open Ploverling
variable {C N : List (Box d)}
open Coucal
open Barnowl
open Whitecap
open Longclaw
open Weaverbird
open Waterpipit
open Beecreeper
open Treefinch
open Honeyguide
theorem prices (n : Nat) :
    n*tariff 11 n≤30 ∧ n*tariff 11 n≤20+2*n := by
  by_cases z : 11≤n
  · simp [Heronbill.tariff,Nat.sub_eq_zero_of_le z]
  have s : ∀ l : Fin 11, l.val*tariff 11 l.val≤30 ∧
      l.val*tariff 11 l.val≤20+2*l.val := by decide
  exact s ⟨n,by omega⟩

theorem single (n : Nat) (b c : Box d) :
    n*tariff 11 n*spill b c≤
      fee b c+2*(n*upward b c) := by
  by_cases p : Rise b c
  · simp only [fee,spill,upward,ite_eq_left p,ite_eq_right p.1]
    have s := Nat.mul_le_mul_right (headcount b c) (prices n).2
    rw [Nat.add_mul,Nat.mul_assoc 2] at s
    exact s
  rw [fee,ite_eq_right p]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (prices n).1) (Nat.le_add_right _ _)

theorem class_bound (h : CometCore.Twice L) :
    2^d*total L (Pochard.cost L (tariff 11)) ≤
      70*duos L uneven + 2^d*total L (fun b => total L (remote b)) := by
  apply Nat.le_trans (Pochard.weighted h _)
  apply Nat.le_trans _ (Nat.add_le_add (pooled L) (Honeyguide.discount h))
  rw [←total_scale,←total_plus]
  apply total_le
  intro b _
  rw [runoff,←total_scale,←total_scale,←total_plus]
  exact total_le L _ _ (fun c _ => single _ b c)

end Ternary.Millbird
