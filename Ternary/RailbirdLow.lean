import Ternary.RailbirdBudget

/-! The low bit of any panel, even without evenness, saves at most one. -/
namespace Ternary.Railbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear

theorem single {v} (h : Single L v) (f : Nat → Nat) (z : f 0=0) :
    Greylag.four (fun u => save (cut (sheet L f) u))=2*save (sheet (Row L) f) := by
  rcases show v=0 ∨ v=1 ∨ v=2 by omega with rfl|rfl|rfl <;>
    simp [Greylag.four,cut_def,sheet,single_sum h,overlap,Side.hit,z,blank,Nat.two_mul] <;> rfl

theorem free {f : Nat → Nat} (h : DoubleSide L) :
    cut (sheet L f) none=sheet (Row L) (shift f) := by
  funext w;unfold cut sheet shift
  exact congrArg f (double_sum h w)

theorem fixed (L : List (Box (d+1))) (f : Nat → Nat) (a : Fin 3) :
    cut (sheet L f) (some a) = sheet (crop (some a) L) f := by
  funext w;exact congrArg f (letter_sum L a w)

theorem low_price (h : Panel A) : save (sheet A low)≤1 := by
  induction d with
  | zero => rw [save];omega
  | succ d ih =>
    rcases fork h with k|⟨v,k⟩
    · rw [save,Greylag.four,free k,zero_sheet,blank,fixed,fixed,fixed]
      have p (a) := ih (panel_sub h (crop_row _ (some a)))
      have := p 0;have := p 1;have := p 2;omega
    rw [save,single k low rfl]
    have := ih (panel_sub h (L:=Row A) (fun _ m => m));omega

theorem free_price (h : Panel L) (k : DoubleSide L) :
    save (cut (bit L) none)≤1 := by
  change save (cut (sheet L high) none)≤1
  rw [free k,high_shift]
  exact low_price (panel_sub h (fun _ m => m))

end Ternary.Railbird
