import Ternary.OrangechatOrder

/-! The seven-residue price and a necessary condition for a crowded neighbourhood. -/
namespace Ternary.Orangechat
open Lower Chart
set_option maxHeartbeats 4710000
set_option maxRecDepth 4716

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
open Sunangel
open Wryneck
theorem all_meet (b : Box d) (L : List (Box d)) :
    Goldcrest.AllMeet (graft b L) := by
  intro a u c v
  obtain ⟨p,t⟩ := clique ((same_key u).trans (same_key v).symm)
  obtain ⟨i,j⟩ := Nat.mul_ne_zero_iff.mp t
  exact ⟨p,(CometCore.hitBit a p).resolve_left i,(CometCore.hitBit c p).resolve_left j⟩

theorem charge (h : CometCore.Twice L) (u : b∈L) (q : drops L b≤1) :
    28*CometCore.weight (graft b L)+Bluethroat.tax (Shorelark.degree L b+1)*2^d ≤
      32*(Shorelark.degree L b+1)*2^d := by
  have w := local_double h q
  have n : 0<(graft b L).length := by rw [order u];omega
  have v := Bluethroat.charge_panel (Bluethroat.clique (all_meet b L) w) w n
  rwa [order u] at v

theorem crowded (h : CometCore.Twice L) (u : b∈L)
    (q : 2*pairs b+1<Shorelark.degree L b) : 2≤drops L b := by
  by_cases e : drops L b≤1
  · have := cap h u e;omega
  omega

end Ternary.Orangechat
