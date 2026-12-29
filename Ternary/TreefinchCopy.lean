import Ternary.TreefinchProject

/-! Every member meets the external box, with the incidence weights of the projection. -/
namespace Ternary.Treefinch
open Lower Chart
set_option maxHeartbeats 4640000
set_option maxRecDepth 4646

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
theorem Inside.live_copy (w : Inside b c) (v : live b a) : live a c := by
  obtain ⟨p,h⟩ := v
  obtain ⟨e,f⟩ := Nat.mul_ne_zero_iff.mp h
  exact ⟨p,Nat.mul_ne_zero f (w p e)⟩

theorem hits_class (v : live b c) (w : ¬StepOut b c) (r : key b=key a) :
    live a c ∧ headcount a c=headcount (project b c) a := by
  obtain ⟨p,q,y⟩ := projection v w
  have s := p.trans r
  have u := clique s
  have z := q.live_copy u
  refine ⟨z,?_⟩
  have f := first_bill u
  rw [(pair s).2.1,y a r] at f
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) ((first_bill z).trans f.symm)

theorem trace_inside (e : Inside b c) (x : Window d) :
    trace x b c=vol x b := by
  have g : inter b c=hit b := by
    funext p
    unfold inter
    rcases CometCore.hitBit b p with v|v
    · simp [v]
    rw [(CometCore.hitBit c p).resolve_left (e p (by omega)),Nat.mul_one]
  rw [trace,g,mass_hit]

end Ternary.Treefinch
