import Ternary.RailbirdSaving

/-! A mask completion forces an integral bound on the root saving. -/
namespace Ternary.Railbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear

theorem budget (f : Signal d) (h : ∀ w, 1≤f w%2+total M (mark w)) :
    2^d≤save f+M.length := by
  induction d with
  | zero =>
    have e := h ()
    cases M with
    | nil => exact e
    | cons b M => rw [List.length_cons,Nat.pow_zero];omega
  | succ d ih =>
    have v (u : Cut) (w : Window d) : 1≤cut f u w%2+total (crop u M) (mark w) := by
      rw [←mark_crop];exact h (u,w)
    have g := four_mono (fun u => ih _ (v u))
    rw [four_add,crop_len] at g
    rw [show Greylag.four (fun _ => 2^d)=4*2^d from by simp only [Greylag.four];omega] at g
    rw [Nat.pow_succ,save]
    omega

theorem completion (h : Mixed A M) : 2^d≤save (bit A)+M.length := by
  apply budget;intro w
  have := mixed_charge h w
  unfold bit at *
  omega

variable {V : List (List (Box d))}

theorem flatten_high (e : Solid V) (w : Window d) :
    bit V.flatten w=total V (fun C => bit C w)%2 := by
  induction V with
  | nil => simp [bit]
  | cons C V ih =>
    have h := ih (fun D m => e D (List.mem_cons_of_mem _ m))
    have r := e C List.mem_cons_self w
    have y : total (C++V.flatten) (vol w)=total C (vol w)+total V.flatten (vol w) := by
      simp [total]
    rw [List.flatten_cons,total_cons]
    simp only [bit,y] at h ⊢
    omega

end Ternary.Railbird
