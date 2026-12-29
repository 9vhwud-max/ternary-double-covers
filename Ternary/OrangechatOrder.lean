import Ternary.OrangechatChart

/-! The neighbourhood order belongs to the all-pair numerical spectrum. -/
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
theorem order (u : b∈L) :
    (graft b L).length=Shorelark.degree L b+1 := by
  have w : adj b b=1 := by simp [adj,clique (b:=b) rfl]
  have t := member (adj b) u
  rw [w] at t
  rw [Sunangel.length,Shorelark.degree]
  omega

theorem spectrum (h : CometCore.Twice L) (u : b∈L) (q : drops L b≤1) :
    ∃ t, Tilia.Atlas (pairs b) (Shorelark.degree L b+1) t := by
  obtain ⟨k,e,G,v,w,r⟩ := transfer (b:=b) (local_double h q) (fun a m => same_key m)
  rw [order u] at r
  obtain ⟨t,z,_⟩ := Tilia.profile v w (by omega)
  rw [r,e] at z
  exact ⟨t,z⟩

theorem cap (h : CometCore.Twice L) (u : b∈L) (q : drops L b≤1) :
    (pairs b=0 ∧ Shorelark.degree L b=1) ∨
    Shorelark.degree L b<2*pairs b ∨
    (Shorelark.degree L b=2*pairs b ∧ (pairs b=1 ∨ pairs b=4)) := by
  obtain ⟨t,v⟩ := spectrum h u q
  have := v.size_upper
  omega

end Ternary.Orangechat
