import Ternary.LongclawCharges

/-! The coordinatewise predicted third word in a key class. -/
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
/-- For equal keys, retain equal sides and take the third omission at a disagreement. -/
def nextSide : Side → Side → Side
  | .omitOne i,.omitOne j =>
      if i=j then .omitOne i else .omitOne (Shortwing.other i j)
  | s,_ => s

def third : {n : Nat} → Box n → Box n → Box n
  | 0,_,_ => ()
  | _+1,(s,b),(t,c) => (nextSide s t,third b c)

theorem local_pair (s t : Side) (e : kind s=kind t) :
    kind (nextSide s t)=kind s ∧ drop s t=drop t s ∧
    (drop s t=0 → s=t) ∧
    (drop s t=1 → ∀ i, (nextSide s t).hit i+2*(s.hit i*t.hit i)=s.hit i+t.hit i) := by
  cases s <;> cases t <;> rename_i i j <;> revert i j <;> decide +kernel

theorem pair (e : key b=key c) :
    key (third b c)=key b ∧ depth b c=depth c b ∧
      (depth b c=0 → b=c) := by
  induction d with
  | zero => exact ⟨rfl,rfl,fun _ => by cases b;cases c;rfl⟩
  | succ d ih =>
    obtain ⟨s,b⟩ := b
    obtain ⟨t,c⟩ := c
    obtain ⟨x,y⟩ := Prod.mk.inj e
    obtain ⟨f,g,l,_⟩ := local_pair s t x
    obtain ⟨i,j,k⟩ := ih y
    refine ⟨?_,?_,?_⟩
    · rw [third,key,key,f,i]
    · rw [Saltator.depth,Saltator.depth,g,j]
    intro v
    rw [Saltator.depth] at v
    rw [l (by omega),k (by omega)]

end Ternary.Weaverbird
