import Ternary.BarnowlDensity

/-! Leave a singleton side without attracting any fresh box meeting that singleton. -/
namespace Ternary.Whitecap
open Lower Chart
set_option maxHeartbeats 4580000
set_option maxRecDepth 4586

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
/-- A pair side facing a singleton, with the direction remembered. -/
def StepOut : {n : Nat} → Box n → Box n → Prop
  | 0,_,_ => False
  | _+1,(s,b),(t,c) => isPair t < isPair s ∨ StepOut b c

theorem directions (v : MixedAxis b c) : StepOut b c ∨ StepOut c b := by
  induction d with
  | zero => exact False.elim v
  | succ d ih =>
    obtain ⟨s,b⟩ := b
    obtain ⟨t,c⟩ := c
    rw [MixedAxis] at v
    rw [StepOut,StepOut]
    rcases v with e|e
    · omega
    exact (ih e).imp Or.inr Or.inr

/-- A move away from c can lose c, but no new box meeting c can enter. -/
def Escape (b c : Box d) :=
  ∃ p q, hit b p≠0 ∧ hit c p≠0 ∧ hit b q≠0 ∧ hit c q=0 ∧
    ∀ a, live a c → hit a q≠0 → hit a p≠0

theorem letters (g : Hits s t) (z : isPair t<isPair s) :
    ∃ i j, s.hit i≠0 ∧ t.hit i≠0 ∧ s.hit j≠0 ∧ t.hit j=0 ∧
      ∀ k : Side, k.hit i≠0 ∨ ¬Hits k t := by
  cases s with
  | one i => cases t <;> contradiction
  | omitOne i =>
    cases t with
    | omitOne k => contradiction
    | one j =>
      clear z
      refine ⟨j,Shortwing.other i j,?_⟩
      refine ⟨?_,?_,?_,?_,?_⟩
      · revert g;revert i j;decide +kernel
      · clear g;revert j;decide +kernel
      · revert g;revert i j;decide +kernel
      · revert g;revert i j;decide +kernel
      clear g
      intro k
      cases k <;> rename_i l <;> revert l j <;> decide +kernel

theorem escape (v : live b c) (w : StepOut b c) : Escape b c := by
  induction d with
  | zero => exact False.elim w
  | succ d ih =>
    obtain ⟨s,b⟩ := b
    obtain ⟨t,c⟩ := c
    obtain ⟨g,e⟩ := meet_head v
    rw [StepOut] at w
    rcases w with u|u
    · obtain ⟨i,j,r,f,y,z,k⟩ := letters g u
      obtain ⟨p,a⟩ := e
      obtain ⟨m,n⟩ := Nat.mul_ne_zero_iff.mp a
      refine ⟨(i,p),(j,p),Nat.mul_ne_zero r m,Nat.mul_ne_zero f n,
        Nat.mul_ne_zero y m,by simp [hit,z],?_⟩
      rintro ⟨l,a⟩ h q
      have o := (k l).resolve_right (fun p => p (meet_head h).1)
      exact Nat.mul_ne_zero o (Nat.mul_ne_zero_iff.mp q).2
    obtain ⟨p,q,r,f,y,z,k⟩ := ih e u
    obtain ⟨i,l⟩ := g
    obtain ⟨m,n⟩ := Nat.mul_ne_zero_iff.mp l
    refine ⟨(i,p),(i,q),Nat.mul_ne_zero m r,Nat.mul_ne_zero n f,
      Nat.mul_ne_zero m y,by simp [hit,z],?_⟩
    rintro ⟨j,a⟩ h o
    obtain ⟨p',q'⟩ := Nat.mul_ne_zero_iff.mp o
    exact Nat.mul_ne_zero p' (k a (meet_head h).2 q')

end Ternary.Whitecap
