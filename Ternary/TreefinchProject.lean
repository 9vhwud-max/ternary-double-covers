import Ternary.BeecreeperCredit

/-! A single test box represents a whole key against a larger pair set. -/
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
/-- Project an entering box onto the singleton coordinates of an entire key. -/
def pin : Side → Side → Side
  | .one j,_ => .one j
  | .omitOne _,t => t

def project : {n : Nat} → Box n → Box n → Box n
  | 0,_,_ => ()
  | _+1,(s,b),(t,c) => (pin s t,project b c)

theorem side (s t : Side) (g : Hits s t) (p : ¬isPair t<isPair s) :
    kind (pin s t)=kind s ∧
    (∀ i, (pin s t).hit i≠0 → t.hit i≠0) ∧
    ∀ l : Side, kind s=kind l → drop l (pin s t)=drop l t := by
  refine ⟨?_,?_,?_⟩
  · cases s <;> cases t <;> rename_i i j <;> revert i j <;> decide +kernel
  · cases s <;> cases t <;> rename_i i j <;> revert i j <;> decide +kernel
  intro l
  cases s <;> cases t <;> cases l <;> rename_i i j k <;> revert i j k <;> decide +kernel

def Inside (b c : Box d) := ∀ p, hit b p≠0 → hit c p≠0

theorem projection (v : live b c) (w : ¬StepOut b c) :
    key (project b c)=key b ∧ Inside (project b c) c ∧
    ∀ a, key b=key a → depth a (project b c)=depth a c := by
  induction d with
  | zero => exact ⟨rfl,fun _ f => f,fun _ _ => rfl⟩
  | succ d ih =>
    obtain ⟨s,b⟩ := b
    obtain ⟨t,c⟩ := c
    obtain ⟨g,f⟩ := meet_head v
    rw [StepOut] at w
    obtain ⟨x,y,z⟩ := side s t g (fun p => w (.inl p))
    obtain ⟨r,i,j⟩ := ih f (fun p => w (.inr p))
    refine ⟨?_,?_,?_⟩
    · rw [project,key,key,x,r]
    · rintro ⟨k,p⟩ u
      obtain ⟨m,n⟩ := Nat.mul_ne_zero_iff.mp u
      exact Nat.mul_ne_zero (y _ m) (i p n)
    rintro ⟨l,a⟩ e
    obtain ⟨o,q⟩ := Prod.mk.inj e
    rw [project,Saltator.depth,Saltator.depth,z l o,j a q]

end Ternary.Treefinch
