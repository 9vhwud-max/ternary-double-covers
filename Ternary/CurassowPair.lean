import Ternary.CurassowLater

/-! A reachability test for discarded units with a second open slot to the right. -/
namespace Ternary.Curassow
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird

def fires : {d : Nat} → Signal d → Nat → Prop
  | 0, _, _ => False
  | _+1, f, 0 => pulse f=1
  | _+1, f, k+1 => ∃ u, fires (cut f u) k

theorem low_pair (h : Panel A) {t : Nat} (p : fires (firstBit A) t) :
    ∃ j k : Fin d, j.val=t ∧ j.val<k.val ∧ OpenAxis (firstBit A) j ∧
      OpenAxis (firstBit A) k := by
  induction d generalizing t with
  | zero => simp [fires] at p
  | succ d ih =>
    cases t with
    | zero =>
      rw [fires] at p
      obtain ⟨i,s⟩ := later_open h p
      exact ⟨0,i.succ,rfl,Nat.zero_lt_succ _,now_open h p,s⟩
    | succ t =>
      rw [fires] at p
      obtain ⟨u,v⟩ := p
      rw [low_child] at v
      obtain ⟨j,k,a,b,c,e⟩ := ih (panel_sub h (crop_row A u)) v
      rw [←low_child] at c e
      exact ⟨j.succ,k.succ,by simp [a],Nat.succ_lt_succ b,open_lift c,open_lift e⟩

theorem mark_axis {b : Box d} {w : Window d} (e : mark w b=1) (j : Fin d) :
    shows (axis w j) (axis b j)=1 := by
  induction d with
  | zero => exact Fin.elim0 j
  | succ d ih =>
    obtain ⟨u,w⟩ := w
    have k : shows u b.1*mark w b.2=1 := (peel b u w).symm.trans e
    cases j using Fin.cases with
    | zero => exact Nat.eq_one_of_mul_eq_one_right k
    | succ j => exact ih (Nat.eq_one_of_mul_eq_one_left k) j

end Ternary.Curassow
