import Ternary.WaterpipitExchange

/-! A distance-one pair in the same key always admits a mask exchange. -/
namespace Ternary.Waterpipit
open Lower Chart
set_option maxHeartbeats 4620000
set_option maxRecDepth 4626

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
theorem twins (e : key b=key c) (v : depth b c=1) (p : Point d) :
    hit (third b c) p + 2*(hit b p*hit c p)=hit b p+hit c p := by
  induction d with
  | zero => contradiction
  | succ d ih =>
    obtain ⟨s,b⟩ := b
    obtain ⟨t,c⟩ := c
    obtain ⟨i,p⟩ := p
    obtain ⟨r,l⟩ := Prod.mk.inj e
    obtain ⟨_,_,z,w⟩ := local_pair s t r
    rw [Saltator.depth] at v
    change (nextSide s t).hit i*hit (Weaverbird.third b c) p+
      2*(s.hit i*hit b p*(t.hit i*hit c p))=s.hit i*hit b p+t.hit i*hit c p
    by_cases u : drop s t=0
    · have y := z u
      subst t
      have n : nextSide s s=s := by cases s <;> simp [nextSide]
      rw [n]
      have k := ih l (by omega) p
      have a : s.hit i=0 ∨ s.hit i=1 := by
        have aux (s : Side) (i : Fin 3) : s.hit i=0 ∨ s.hit i=1 := by
          cases s <;> rename_i j <;> revert i j <;> decide +kernel
        exact aux s i
      rcases a with j|j <;> simp [j,k]
    have m := w (by omega) i
    have y := (pair l).2.2 (by omega)
    subst c
    have q : third b b=b := by
      have a := perimeter (b:=b) (c:=b) (a:=b) rfl rfl
      rw [Whipbird.loop_depth] at a
      exact ((pair (b:=b) (c:=third b b) (pair (b:=b) rfl).1.symm).2.2 (by omega)).symm
    rw [q]
    rcases CometCore.hitBit b p with j|j <;> simp [j,m]

theorem far (h : DawnMix.Mixed L M) (z : Reduced L M)
    (t : L.Perm (b::c::B)) (e : key b=key c) : 2≤depth b c := by
  by_cases g : depth b c=0
  · rw [(pair e).2.1]
    exact containment h z t (clique e) g
  by_cases y : depth b c=1
  · obtain ⟨a,w⟩ := CometInd.meet (clique e)
    have v := exchange (a:=a) (A:=[third b c]) h z t (by
      intro p
      rw [←w]
      change hit (third b c) p+0+2*(hit b p*hit c p)=_
      rw [Nat.add_zero,twins e y])
    contradiction
  omega

end Ternary.Waterpipit
