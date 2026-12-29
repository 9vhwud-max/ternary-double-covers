import Ternary.ShorelarkSum

/-! An explicit degree tariff with exactly one exceptional value. -/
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
/-- Price per occurrence, in units of 1/756. The last two slopes round up. -/
def quote (r : Nat) :=
  if r≤2 then 252+126*r
  else if r≤4 then 378+63*r
  else if r≤8 then 504+(63*r+1)/2
  else 630+(63*r+3)/4

def tri (r : Nat) := if r=2 then 1 else 0
def saving (r : Nat) := 326+85*r+8*tri r-quote r

theorem fits : Shorelark.Fits 126 quote := by
  intro r
  unfold quote
  split
  · exact ⟨0,by omega⟩
  split
  · exact ⟨1,by omega⟩
  split
  · exact ⟨2,by omega⟩
  exact ⟨3,by omega⟩

theorem account (r : Nat) :
    quote r+saving r=326+85*r+8*tri r := by
  unfold saving quote tri
  repeat' first | omega | split

theorem separate (r : Nat) (h : r≠2) : 14≤saving r ∧ 22*r≤52+saving r := by
  unfold saving quote tri
  repeat' first | omega | split

theorem small :
    saving 1=33 ∧ saving 2=0 ∧ saving 3=14 ∧ saving 4=36 ∧ saving 5=89 := by
  decide

end Ternary.Pinefinch
