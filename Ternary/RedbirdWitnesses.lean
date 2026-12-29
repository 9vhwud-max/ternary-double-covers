import Ternary.RedbirdTest

/-! One private test point per cut, simultaneously valid for all competing partitions. -/
namespace Ternary.Redbird
open Lower Chart
set_option maxHeartbeats 4590000
set_option maxRecDepth 4596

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
theorem tests (v : live b c) : ∃ P, Test b c P := by
  induction d with
  | zero => exact ⟨[],rfl,by simp,by simp⟩
  | succ d ih =>
    obtain ⟨s,b⟩ := b
    obtain ⟨t,c⟩ := c
    obtain ⟨g,f⟩ := meet_head v
    obtain ⟨P,h⟩ := ih f
    obtain ⟨i,w⟩ := g
    obtain ⟨r,l⟩ := Nat.mul_ne_zero_iff.mp w
    obtain ⟨e,o,m⟩ := extension h r l
    have x : drop s t=0 ∨ drop s t=1 ∧ ∃ j, s.hit j≠0 ∧ t.hit j=0 := by
      have aux (s t : Side) (k : Hits s t) :
          drop s t=0 ∨ drop s t=1 ∧ ∃ j, s.hit j≠0 ∧ t.hit j=0 := by
        cases s <;> cases t <;> rename_i a b <;> revert a b <;> decide +kernel
      exact aux s t ⟨i,w⟩
    rcases x with u|⟨u,j,k,n⟩
    · refine ⟨extend i P,⟨?_,o,?_⟩⟩
      · rw [e,h.size,Saltator.depth,u,Nat.zero_add]
      rintro ⟨a,b⟩
      exact m a b
    obtain ⟨q,y⟩ := f
    obtain ⟨z,t'⟩ := Nat.mul_ne_zero_iff.mp y
    refine ⟨(j,q)::extend i P,⟨?_,?_,?_⟩⟩
    · change (extend i P).length+1=_
      rw [e,h.size,Saltator.depth,u,Nat.add_comm]
    · intro p b'
      rcases List.mem_cons.mp b' with rfl|a
      · exact ⟨Nat.mul_ne_zero k z,by simp [hit,n]⟩
      exact o _ a
    rintro ⟨s',a⟩ w'
    change hit (d:=d+1) (s',a) (j,q)+total (extend i P) (hit (d:=d+1) (s',a))≤1
    have p := m s' a w'
    by_cases e' : hit (d:=d+1) (s',a) (j,q)=0
    · omega
    have e'' : s'.hit i=0 := by
      apply Classical.byContradiction
      intro b'
      apply w'
      refine ⟨(i,q),?_⟩
      rw [Forktail.product]
      exact Nat.mul_ne_zero (Nat.mul_ne_zero b' l)
        (Nat.mul_ne_zero (Nat.mul_ne_zero_iff.mp e').2 t')
    rw [extend_sum,e'',Nat.zero_mul]
    have := CometCore.hitBit (d:=d+1) (s',a) (j,q)
    omega

end Ternary.Redbird
