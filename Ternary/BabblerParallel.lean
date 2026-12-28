import Ternary.BabblerTag

/-! Perpendicular triggers cannot lift two planes that meet. -/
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

variable {v : α → Signal 5} {a b : α}

theorem parallel_tags (h : Start S v) (ma : a∈S) (mb : b∈S) (r : a≠b)
    (p : MeetPoint (twin (v a)) (twin (v b))) (x : Tagged (v a))
    (y : Tagged (mirror (v b))) : False := by
  obtain ⟨i,f⟩ := x.2
  obtain ⟨j,g⟩ := y.2
  obtain ⟨u,q⟩ := p
  have w := Nat.le_trans (twice_total (fun a => v a (Nene.here (d:=5) (i,j,u))) ma mb r)
    (h.2 (i,j,u))
  exact (Nat.not_le_of_lt (show 1<2 by decide))
    (Nat.le_trans q (Nat.le_trans (Nat.add_le_add (f j u) (g i u)) w))

theorem common_tag (h : Start S v) (ma : a∈S) (mb : b∈S) (r : a≠b)
    (p : MeetPoint (twin (v a)) (twin (v b))) (x : Tagged (v a))
    (s : Special (twin (v b))) : Tagged (v b) :=
  (direction (h.1 b mb) s).resolve_right (parallel_tags h ma mb r p x)

theorem extra_four {f : Signal 5} (h : Tagged f)
    (s : Special (twin f)) : save (twin f)+4≤save (cut f none) := by
  have p := high_parent h.1 s
  obtain ⟨C,k,y⟩ := (good_cut (.inl h.1) none).resolve_left s.1
  have t : save (twin f)≤1 := by
    unfold twin;rw [y];exact low_price k
  omega

end Ternary.Babbler
