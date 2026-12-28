import Ternary.BabblerBudget

/-! A seven-unit leaf forces at least thirty-four units at its physical root. -/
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

variable {v : α → Signal 5} {P : List (Box 5)}

def both (S : List α) (v : α → Signal 5) (P : List (Box 5)) :=
  Railbird.base S (fun a => twin (v a))+(crop none (crop none P)).length

theorem seven_tag (h : Start S v) (e : Covered S v P) (n : both S v P≤7) :
    19≤Railbird.base S (lower v none)+(crop none P).length ∨
    19≤Railbird.base S (lower (fun a => mirror (v a)) none)+
      (crop none (P.map turn)).length := by
  have g : Good S (fun a => twin (v a)) :=
    branch_good (branch_good (start_good h) none) none
  have t : Covered S (fun a => twin (v a)) (crop none (crop none P)) :=
    branch_cover (branch_cover e none) none
  have q := bare g t
  obtain ⟨a,ma,b,mb,c,mc,r,s,l,pa,pb,pc,ab,ac,_⟩ := trio g t n
  obtain ⟨m,w⟩ := mask_two P
  rcases direction (h.1 a ma) pa with x|x
  · have := twelve h ma mb mc r s l pa pb pc ab ac x
    left;omega
  have y := twelve (mirror_start h) ma mb mc r s l pa pb pc ab ac x
  simp only [twin_turn] at y
  right;omega

theorem charge (h : Start S v) (e : Covered S v P) (n : both S v P≤7) :
    34≤Railbird.base S v+P.length := by
  rcases seven_tag h e n with a|a
  · have := tag_branch h e;omega
  have q := tag_branch (mirror_start h) (mirror_cover e)
  rw [same_root h,List.length_map] at q
  omega

end Ternary.Babbler
