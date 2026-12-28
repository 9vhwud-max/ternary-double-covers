import Ternary.BabblerParallel

/-! The three panels cost at least twelve extra units on the tag-star branch. -/
namespace Ternary.Babbler
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow Nunbird
variable {α : Type} {S : List α} {f : α → Signal d}
  {g : α → Signal (d+1)} {V : List (List (Box d))}
open Nighthawk Fruitcrow
variable {u : α → Signal 3} {B : List (Box 3)} {r : Pattern 3}

theorem trio_total {a b c : α} (f : α → Nat) (ma : a∈S) (mb : b∈S)
    (mc : c∈S) (r : a≠b) (s : a≠c) (t : b≠c) :
    f a+f b+f c≤total S f := by
  let g := fun i => if i=c then 0 else f i
  let h := fun i => if i=c then f i else 0
  have k := twice_total g ma mb r
  have l := top h mc
  have e : f=(fun i => g i+h i) := by
    funext i;unfold g h;split <;> simp
  have m : total S f=total S g+total S h := (congrArg (total S) e).trans (total_plus _ _ _)
  simp only [g,s,t,ite_false] at k
  simp only [h,ite_true] at l
  unfold g h at m
  omega

variable {v : α → Signal 5} {a b c : α}

theorem twelve (h : Start S v) (ma : a∈S) (mb : b∈S)
    (mc : c∈S) (r : a≠b) (s : a≠c) (t : b≠c)
    (pa : Special (twin (v a))) (pb : Special (twin (v b))) (pc : Special (twin (v c)))
    (ab : MeetPoint (twin (v a)) (twin (v b))) (ac : MeetPoint (twin (v a)) (twin (v c)))
    (x : Tagged (v a)) :
    Railbird.base S (fun i => twin (v i))+12≤Railbird.base S (lower v none) := by
  let l := fun i => save (cut (v i) none)-save (twin (v i))
  have y := common_tag h ma mb r ab x pb
  have z := common_tag h ma mc s ac x pc
  have k := extra_four x pa
  have m := extra_four y pb
  have n := extra_four z pc
  have w := trio_total l ma mb mc r s t
  have q : total S (fun i => save (twin (v i)))+total S l≤
      total S (fun i => save (cut (v i) none)) := by
    rw [←total_plus]
    apply total_le
    intro i j
    have w : save (twin (v i))≤save (cut (v i) none) := star_price (good_cut (.inl (h.1 i j)) none)
    unfold l;omega
  change total S (fun i => save (twin (v i)))+12≤total S (fun i => save (cut (v i) none))
  have l₁ : 4≤l a := by unfold l;omega
  have l₂ : 4≤l b := by unfold l;omega
  have l₃ : 4≤l c := by unfold l;omega
  omega

end Ternary.Babbler
