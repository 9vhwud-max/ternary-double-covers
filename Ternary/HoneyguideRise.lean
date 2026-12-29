import Ternary.TreefinchCapacity

/-! Ascent uses a whole key class and can be charged only in one direction. -/
namespace Ternary.Honeyguide
open Lower Chart
set_option maxHeartbeats 4650000
set_option maxRecDepth 4656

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
/-- Strict key ascent, restricted to live physical edges. -/
def Rise (b c : Box d) := key b≠key c ∧ live b c ∧ ¬StepOut b c

noncomputable def rise (b c : Box d) := if Rise b c then 1 else 0
noncomputable def upward (b c : Box d) := if Rise b c then headcount b c else 0

theorem same_direction (e : key b=key a) : StepOut b c ↔ StepOut a c := by
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain ⟨s,b⟩ := b
    obtain ⟨l,a⟩ := a
    obtain ⟨t,c⟩ := c
    obtain ⟨u,v⟩ := Prod.mk.inj e
    rw [StepOut,StepOut,(side_equal s l u).2.1,ih v]

theorem whole (e : key b=key a) (v : Rise b c) : Rise a c := by
  exact ⟨fun g => v.1 (e.trans g),(hits_class v.2.1 v.2.2 e).1,
    fun s => v.2.2 ((same_direction e).mpr s)⟩

theorem one_way (v : Rise b c) : StepOut c b := by
  have g : MixedAxis b c := Classical.byContradiction fun p =>
    v.1 (homogeneous_key v.2.1 p)
  exact (directions g).resolve_left v.2.2

theorem joint (h : CometCore.Twice L) (v : c∈L) (b : Box d) :
    total L (fun a => memberOf b a*upward a c)≤2^d*rise b c := by
  by_cases z : Rise b c
  · rw [rise,ite_eq_left z,Nat.mul_one]
    apply Nat.le_trans _ (Treefinch.capacity h v z.2.1 z.2.2 z.1)
    apply total_le
    intro a _
    apply Nat.mul_le_mul_left
    unfold upward
    split <;> omega
  have g (a) (_ : a∈L) : memberOf b a*upward a c=0 := by
    by_cases e : key b=key a
    · have y : ¬Rise a c := fun p => z (whole e.symm p)
      simp [upward,y]
    simp [memberOf,e]
  rw [Sittella.sum_eq g,total_const,Nat.zero_mul]
  exact Nat.zero_le _

end Ternary.Honeyguide
