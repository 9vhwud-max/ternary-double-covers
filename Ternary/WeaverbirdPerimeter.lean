import Ternary.WeaverbirdThird

/-! A missing triple intersection and perimeter six determine the third occurrence. -/
namespace Ternary.Weaverbird
open Lower Chart
set_option maxHeartbeats 4610000
set_option maxRecDepth 4616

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
open Beardedreedling
theorem column_cost (s t l : Side) (e : kind s=kind t) (f : kind s=kind l) :
    drop s t+drop s l+drop t l=2*drop l (nextSide s t)+3*miss s t l := by
  cases s <;> cases t <;> cases l <;> rename_i i j k <;> revert i j k <;> decide +kernel

/-- Three distances are twice the distance to the predicted third vertex plus three per clash. -/
theorem perimeter (e : key b=key c) (f : key b=key a) :
    depth b c+depth b a+depth c a=
      2*depth a (third b c)+3*clash b c a := by
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain ⟨s,b⟩ := b
    obtain ⟨t,c⟩ := c
    obtain ⟨l,a⟩ := a
    obtain ⟨x,y⟩ := Prod.mk.inj e
    obtain ⟨p,q⟩ := Prod.mk.inj f
    have := column_cost s t l x p
    have := ih y q
    rw [third,Saltator.depth,Saltator.depth,Saltator.depth,Saltator.depth,clash]
    omega

theorem determined (e : key b=key c) (f : key b=key a) (w : ¬Triple b c a)
    (t : depth b c+depth b a+depth c a=6) : a=third b c := by
  have z : clash b c a≠0 := fun v => w (meet_of_zero v)
  have := perimeter e f
  exact (pair (f.symm.trans (pair e).1.symm)).2.2 (by omega)

end Ternary.Weaverbird
