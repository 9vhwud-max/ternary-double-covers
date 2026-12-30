import Ternary.HihiBits

/-! Ordinary marks use the very same projected list. -/
namespace Ternary.Hihi
open Lower Chart
set_option maxHeartbeats 5460000
set_option maxRecDepth 5466

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d k : Nat} {e f : Sheet d} {b c : Box d} {A D M : List (Box d)}
  {B : List (Box (d+1))} {V : List (List (Box d))} {w : Window d}
open Ravenhawk
open Fairyfly
open Bandbird

variable {r : Frame d k}

theorem all_kept (p : Shape r e) (h : Prescribed e A) (a : Shadow e w) :
    cutList r w A = A.map (trim r) := by
  have q : A.filter (kept r w)=A := by
    apply List.filter_eq_self.mpr
    intro b m
    simp [kept,common_factor p (h b m),active_one a]
  rw [cutList,q]

theorem mark_off (h : Obeys e b) (a : ¬Shadow e w) : mark w b=0 := by
  obtain ⟨k,r,p⟩ := frame_of e
  obtain ⟨x,q⟩ := representative r w
  have f : fixedProduct e w%2=0 := Classical.byContradiction (fun z => a (odd_in z))
  have t := keep_mark r w x b
  rw [q] at t
  simpa [kept,common_factor p h,f] using t

theorem charge_off (h : Prescribed e A) (a : ¬Shadow e w) : charge A w=0 := by
  unfold charge
  induction A with
  | nil => rfl
  | cons b A ih =>
    rw [total_cons,mark_off (h b List.mem_cons_self) a,
      ih (fun _ m => h _ (List.mem_cons_of_mem _ m)),Nat.add_zero]

end Ternary.Hihi
