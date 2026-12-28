import Ternary.NighthawkLeaf

/-! A pressure bound at depths four and five. -/
namespace Ternary.Nighthawk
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

theorem tariffs (S : List α) (g : α → Signal (d+1)) (L : List (Box (d+1))) :
    Greylag.four (fun x => Railbird.base S (lower g x)+(crop x L).length)=
      2*(Railbird.base S g+L.length)+hits S g := by
  rw [four_add,Railbird.children,crop_len];omega

theorem four {g' : α → Signal 4} {B : List (Box 4)} (h : Start S g') (e : Covered S g' B) :
    16≤Railbird.base S g'+B.length := by
  have k := tariffs S g' B
  rw [silent h] at k
  have y := four_mono (first_three h e)
  rw [k] at y
  change 32≤_ at y
  omega

theorem clean_four {u : α → Signal 4} {B : List (Box 4)}
    (h : Good S u) (e : Covered S u B) (s : Clean S u) :
    31≤2*(Railbird.base S u+B.length)+hits S u := by
  have v (a : Fin 3) := safe (branch_good h (some a)) (branch_cover e _) (clean_letter s a)
  have w := bare (branch_good h none) (branch_cover e _)
  rw [←tariffs,Greylag.four]
  have := v 0;have := v 1;have := v 2;omega

theorem five {u : α → Signal 5} {B : List (Box 5)}
    (h : Start S u) (e : Covered S u B) :
    127≤4*(Railbird.base S u+B.length)+hits S (lower u none) := by
  have k := tariffs S u B
  rw [silent h,Greylag.four] at k
  have v (a) := four (start_letter h a) (branch_cover e _)
  have w := clean_four (branch_good (start_good h) none) (branch_cover e _) (star_clean h)
  have := v 0;have := v 1;have := v 2;omega

end Ternary.Nighthawk
