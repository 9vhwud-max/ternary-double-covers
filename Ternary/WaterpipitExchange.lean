import Ternary.WeaverbirdJoint

/-! Replace any selected pair by one mask and a residual ordinary list. -/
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
/-- Cut out a mask even if the ordinary list changes on the rest of the cube. -/
theorem add_mask (h : DawnMix.Mixed L M) (z : Reduced L M)
    (f : ∀ p, tally A p+2*hit a p=tally L p) : L.length≤A.length := by
  by_cases g : L.length≤A.length
  · exact g
  have w : DawnMix.Mixed A (a::M) := by
    intro p
    change tally A p+2*(hit a p+tally M p)=2
    have := h p
    have := f p
    omega
  exact z A _ w (by rw [List.length_cons];omega)

theorem exchange (h : DawnMix.Mixed L M) (z : Reduced L M)
    (t : L.Perm (b::c::B)) (f : ∀ p, tally A p+2*hit a p=hit b p+hit c p) :
    2≤A.length := by
  have g (p) : tally (A++B) p+2*hit a p=tally L p := by
    have r : tally (A++B) p=tally A p+tally B p := by simp [tally]
    have e : tally L p=hit b p+(hit c p+tally B p) :=
      total_perm t (fun b => hit b p)
    have := f p
    omega
  have v := add_mask h z g
  rw [t.length_eq,List.length_cons,List.length_cons,List.length_append] at v
  omega

theorem containment (h : DawnMix.Mixed L M) (z : Reduced L M)
    (t : L.Perm (b::c::B)) (u : live b c) (g : depth b c=0) : 2≤depth c b := by
  have w : live c b := by
    obtain ⟨p,r⟩ := u
    exact ⟨p,by simpa [inter,Nat.mul_comm] using r⟩
  obtain ⟨Q,q,f⟩ := Redbird.subtract u
  obtain ⟨A,r,i⟩ := Redbird.subtract w
  have e : Q=[] := List.length_eq_zero_iff.mp (q.trans g)
  subst Q
  rw [←r]
  apply exchange (a:=b) h z t
  intro p
  have y := f p
  have m := i p
  rw [Nat.mul_comm (hit c p)] at m
  change 0+_= _ at y
  omega

end Ternary.Waterpipit
