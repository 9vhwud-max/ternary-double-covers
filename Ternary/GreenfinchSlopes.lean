import Ternary.NeedletailConnected

/-! A pure price scaled to the new directed inequality. -/
namespace Ternary.Greenfinch
open Lower Chart
set_option maxHeartbeats 4680000
set_option maxRecDepth 4686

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
open Millbird
/-- Exact first three slopes, with no rounding at slope 1/4. -/
def price (r : Nat) :=
  if r≤2 then 840+420*r else if r≤4 then 1260+210*r else 1680+105*r

def gain (r : Nat) := 1080+284*r+32*Pinefinch.tri r-price r

theorem fits : Shorelark.Fits 420 price := by
  intro r
  unfold price
  split
  · exact ⟨0,by omega⟩
  split
  · exact ⟨1,by omega⟩
  exact ⟨2,by omega⟩

theorem account (r : Nat) :
    price r+gain r=1080+284*r+32*Pinefinch.tri r := by
  unfold gain price Pinefinch.tri
  repeat' first | omega | split

theorem profile (r : Nat) (v : r≠2) :
    42≤gain r ∧ 179*r≤600+gain r := by
  unfold gain price Pinefinch.tri
  repeat' first | omega | split

theorem sum (L : List (Box d)) :
    Pinefinch.tallyOf price L+Pinefinch.tallyOf gain L =
      1080*L.length+568*CometInd.edges L+32*Pinefinch.tallyOf Pinefinch.tri L := by
  unfold Pinefinch.tallyOf
  rw [←total_plus]
  simp only [account,total_plus,total_scale,total_const,Shorelark.sum_degree]
  omega

theorem pure (h : CometCore.Twice L) (v : Booby.Pure L) :
    2520*CometCore.weight L+2^d*Pinefinch.tallyOf gain L ≤
    2^d*(1080*L.length+568*CometInd.edges L+32*Pinefinch.tallyOf Pinefinch.tri L) := by
  have g := Shorelark.pure h v fits
  rw [←sum,Nat.mul_add]
  exact Nat.add_le_add_right g _

end Ternary.Greenfinch
