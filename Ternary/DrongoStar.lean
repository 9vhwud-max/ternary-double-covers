import Ternary.DrongoPanels

/-! The star prefix produces exactly the ordinary low bits of the seven rows. -/
namespace Ternary.Drongo
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow

def tags (c : Box 6) : Bool :=
  decide (overlap none c.1=1 ∧ overlap none c.2.1=1 ∧ overlap none c.2.2.1=2)

theorem volume (C : List (Box 6)) (h : C.all tags=true) (w : Window 3) :
    total C (vol (cloud w))=2*total (tails C) (vol w) := by
  induction C with
  | nil => rfl
  | cons c C ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    have a := of_decide_eq_true (show decide (overlap none c.1=1 ∧
      overlap none c.2.1=1 ∧ overlap none c.2.2.1=2)=true from h.1)
    have q : vol (cloud w) c=overlap none c.1*(overlap none c.2.1*
        (overlap none c.2.2.1*vol w c.2.2.2)) := rfl
    have t : tails (c::C)=c.2.2.2::tails C := rfl
    rw [total_cons,q,t,total_cons,a.1,a.2.1,a.2.2,ih h.2,Nat.mul_add]
    simp

theorem bridge (C) (m : C∈families) : rowBit C=firstBit (tails C) := by
  have q : families.all (fun C => C.all tags)=true := by decide +kernel
  funext w
  change total C (vol (cloud w))/2%2=total (tails C) (vol w)%2
  rw [volume C (List.all_eq_true.mp q C m),Nat.mul_div_cancel_left _ (by decide)]

def seed := families.map tails

theorem low_joint : together seed firstBit=fun _ => 1 := by
  rw [←joint]
  funext w
  unfold together total seed
  rw [List.map_map]
  apply congrArg (fun l : List Nat => l.sum%2)
  apply List.map_congr_left
  intro C m
  rw [bridge C m];rfl

end Ternary.Drongo
