import Ternary.KiwiSplit

/-! Model realisation and integer price at any test box, even outside the cover. -/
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

theorem realised (h : CometCore.Twice L) (b : Box d) :
    ∃ A B : List (Box (pairs b)), Model A B ∧
      A.length+B.length=(graft b L).length ∧ B.length=drops L b := by
  obtain ⟨k,rfl,f,g,v⟩ := Orangechat.chart b
  obtain ⟨A,B,t⟩ := build L b v
  exact ⟨A,B,⟨t.pa,t.pb,fun p => Nat.le_trans (t.low p) (Sandgrouse.ceiling h _),
    fun p => by rw [t.joint];exact Sunangel.even h _ _⟩,t.total_length,t.count⟩

theorem contacts (h : CometCore.Twice L) (b : Box d) (q : Nat) :
    total L (adj b)≤(q+1)*max 1 (drops L b)+Citrilfinch.price q (pairs b) := by
  obtain ⟨A,B,w,v,t⟩ := realised h b
  rw [←Sunangel.length,←v,←t]
  by_cases r : 0<B.length
  · have z := frontier w r q
    rw [Nat.succ_mul,Nat.max_eq_right r]
    omega
  have f : B=[] := by exact List.eq_nil_of_length_eq_zero (by omega)
  subst B
  have c : CometCore.Twice A := by
    intro p
    have x : (tally A p+0)%2=0 := w.even p
    have y := w.good p
    omega
  have x := peak_bound w.first c
  have y := base_le q (pairs b)
  unfold Citrilfinch.base at y
  simp only [List.length_nil,Nat.max_eq_left (show 0≤1 by decide),Nat.mul_one]
  split at y <;> omega

theorem obstruction (h : CometCore.Twice L) (v : b∈L) (q : Nat) :
    Shorelark.degree L b+1≤(q+1)*max 1 (drops L b)+Citrilfinch.price q (pairs b) := by
  rw [←order v,Sunangel.length]
  exact contacts h b q

end Ternary.Kiwi
