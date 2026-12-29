import Ternary.GreenfinchReduced

/-! Complete every cell of a binary partition without changing its directed depth. -/
namespace Ternary.Sunangel
open Lower Chart
set_option maxHeartbeats 4690000
set_option maxRecDepth 4696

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
/-- Complete a cut of a binary side to a pair by adding the omitted letter. -/
def completeSide : Side → Side → Side
  | .one j,_ => .one j
  | .omitOne _,.omitOne i => .omitOne i
  | .omitOne i,.one j => .omitOne (Shortwing.other i j)

def hull : {n : Nat} → Box n → Box n → Box n
  | 0,_,_ => ()
  | _+1,(s,b),(t,c) => (completeSide s t,hull b c)

/-- A missing letter of a pair becomes a star. Keep all other letters. -/
def look : Side → Fin 3 → Cut
  | .one _,i => some i
  | .omitOne j,i => if i=j then none else some i

def test : {n : Nat} → Box n → Point n → Window n
  | 0,_,_ => ()
  | _+1,(s,b),(j,p) => (look s j,test b p)

theorem table (s t : Side) (v : Hits s t) :
    kind (completeSide s t)=kind s ∧
    drop s (completeSide s t)=drop s t ∧
    (kind s=kind t → completeSide s t=t) ∧
    (¬isPair t<isPair s → completeSide s t=Treefinch.pin s t) ∧
    ∀ i, s.hit i*(completeSide s t).hit i=s.hit i*t.hit i ∧
      Forktail.weight s t (look s i)%2=(completeSide s t).hit i := by
  cases s <;> cases t <;> rename_i i j <;> revert i j <;> decide +kernel

theorem shape (v : live b c) :
    key (hull b c)=key b ∧ depth b (hull b c)=depth b c ∧
    (key b=key c → hull b c=c) ∧
    (¬StepOut b c → hull b c=project b c) := by
  induction d with
  | zero =>
    cases b; cases c
    exact ⟨rfl,rfl,fun _ => rfl,fun _ => rfl⟩
  | succ d ih =>
    obtain ⟨s,b⟩ := b
    obtain ⟨t,c⟩ := c
    obtain ⟨p,q⟩ := meet_head v
    obtain ⟨x,y,z,j,_⟩ := table s t p
    obtain ⟨a,u,w,h⟩ := ih q
    refine ⟨?_,?_,?_,?_⟩
    · rw [hull,key,key,x,a]
    · rw [hull,Saltator.depth,Saltator.depth,y,u]
    · intro r
      obtain ⟨g,f⟩ := Prod.mk.inj r
      rw [hull,z g,w f]
    intro r
    rw [StepOut] at r
    rw [hull,project,j (fun m => r (.inl m)),h (fun m => r (.inr m))]

end Ternary.Sunangel
