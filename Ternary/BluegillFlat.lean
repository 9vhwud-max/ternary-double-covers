import Ternary.RoughlegSpread

/-! Physical volume and removal of pairs of identical exceptions. -/
namespace Ternary.Bluegill
open Lower Chart
set_option maxHeartbeats 4730000
set_option maxRecDepth 4736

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

theorem volume (h : Model A B) : 2^d*A.length≤2*3^d := by
  induction d with
  | zero =>
    have y : tally A ()=A.length := by
      have e : total A (fun x => hit x ())=total A (fun _ => 1) := by
        exact Sittella.sum_eq (fun x _ => rfl)
      rw [total_const,Nat.one_mul] at e
      exact e
    have v := h.good ()
    rw [y] at v
    simpa using v
  | succ d ih =>
    have w (v : Fin 3) : 2^d*Roughleg.part A 0 v≤2*3^d := ih (h.slice 0 v)
    have r := Nat.add_le_add (Nat.add_le_add (w 0) (w 1)) (w 2)
    rw [←Nat.mul_add,←Nat.mul_add,triple h.first] at r
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_assoc]
    omega

theorem flat_count (w : Flat B) (m : c∈B) (p : Point d) :
    tally B p=hit c p*B.length := by
  rw [←total_const]
  exact Sittella.sum_eq (L:=B) (f:=fun x => hit x p) (fun x hx => by rw [w x hx c m])

theorem flat_even (h : Model A B) (w : Flat B) (n : 0<B.length) (e : B.length%2=0) :
    CometCore.Twice A := by
  obtain ⟨c,m⟩ := List.exists_mem_of_length_pos n
  intro p
  have a := h.even p
  rw [flat_count w m] at a
  have u := h.good p
  rcases CometCore.hitBit c p with z|z <;> rw [z] at a <;> omega

theorem flat_odd (h : Model A B) (w : Flat B) (m : c∈B) (e : B.length%2=1) :
    CometCore.Twice (c::A) := by
  intro p
  change hit c p+tally A p=0 ∨ hit c p+tally A p=2
  have a := h.even p
  rw [flat_count w m] at a
  have u := h.good p
  rcases CometCore.hitBit c p with z|z <;> rw [z] at a ⊢ <;> omega

end Ternary.Bluegill
