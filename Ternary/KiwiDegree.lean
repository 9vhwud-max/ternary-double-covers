import Ternary.KiwiRealise

/-! Simultaneous neighbourhood bounds in terms of pair losses. -/
namespace Ternary.Kiwi
open Lower Chart
set_option maxHeartbeats 4750000
set_option maxRecDepth 4756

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
open Orangechat
variable {i : Fin (d+1)} {v : Fin 3}

open Roughleg

open Bluegill

open Citrilfinch

theorem rate (h : CometCore.Twice L) (v : b∈L) (n : 0<drops L b)
    {j : Nat} (r : j≤pairs b) :
    2^j*(Shorelark.degree L b+1)≤
      2^j*((2*(pairs b-j)+1)*drops L b)+2*3^j := by
  obtain ⟨A,B,w,a,t⟩ := realised h b
  have z := interpolate w (by omega) r
  rw [←order v,←a,←t,Nat.succ_mul,Nat.mul_add,Nat.mul_add]
  omega

theorem ceiling (h : CometCore.Twice L) (v : b∈L) (k : 0<pairs b) :
    Shorelark.degree L b+1≤(2*pairs b+1)*max 1 (drops L b) := by
  by_cases n : 0<drops L b
  · obtain ⟨A,B,w,a,t⟩ := realised h b
    have z := exact_slope w (by omega) k
    rw [Nat.max_eq_right n,←order v,←a,←t,Nat.succ_mul]
    omega
  rw [Nat.max_eq_left (show drops L b≤1 by omega),Nat.mul_one]
  have := Orangechat.cap h v (by omega)
  omega

theorem ten (h : CometCore.Twice L) (v : b∈L) (k : pairs b=10) (r : drops L b≤2) :
    Shorelark.degree L b≤31 := by
  have u := obstruction h v 10
  rw [k,show Citrilfinch.price 10 10=10 by decide] at u
  omega

end Ternary.Kiwi
