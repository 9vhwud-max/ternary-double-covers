import Ternary.BandbirdSlots

/-! Active faces have coefficient one and the other faces have even coefficient. -/
namespace Ternary.Bandbird
open Lower Chart
set_option maxHeartbeats 5450000
set_option maxRecDepth 5456

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d k : Nat} {e f : Sheet d} {b c : Box d} {A D M : List (Box d)}
  {B : List (Box (d+1))} {V : List (List (Box d))} {w : Window d}
open Ravenhawk
open Fairyfly

variable {r : Frame d k}

theorem odd_in (h : fixedProduct e w%2≠0) : Shadow e w := by
  induction d with
  | zero => trivial
  | succ d ih =>
    rw [fixedProduct,Nat.mul_mod] at h
    refine ⟨?_,ih (fun a => by simp [a] at h)⟩
    intro s a
    by_cases g : overlap w.1 s%2=0
    · simp [a,g] at h
    unfold shows;omega

theorem available (e : Sheet d) : ∃ w, Shadow e w := by
  induction d with
  | zero => exact ⟨(),trivial⟩
  | succ d ih =>
    obtain ⟨z,h⟩ := ih e.2
    cases a : e.1 with
    | none => exact ⟨(none,z),by simp [Shadow,a,h]⟩
    | some s =>
      obtain ⟨u,p⟩ : ∃ u, shows (some u) s=1 := by
        clear a;cases s <;> rename_i j <;> revert j <;> decide
      exact ⟨(some u,z),by simp [Shadow,a,h,p]⟩

theorem face_sum (p : Shape r e) (h : Prescribed e A) (w : Window d) (x : Window k) :
    total A (vol (plug r w x)) =
      fixedProduct e w * total (A.map (trim r)) (vol x) := by
  induction A with
  | nil => simp [total]
  | cons b A ih =>
    rw [total_cons,product,common_factor p (h b List.mem_cons_self),
      ih (fun _ m => h _ (List.mem_cons_of_mem _ m)),List.map_cons,total_cons,Nat.mul_add]

end Ternary.Bandbird
