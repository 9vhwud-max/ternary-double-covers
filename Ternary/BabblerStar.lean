import Ternary.BabblerMirror

/-! A single star cannot increase the price of a legal signal. -/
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

theorem star_price {f : Signal (d+1)} (h : LegalBit f) :
    save (cut f none)≤save f := by
  rcases h with ⟨C,p,t,rfl⟩|⟨C,p,rfl⟩
  · rcases fork p with q|⟨v,k⟩
    · have y := free_price p q
      have l := exact_save p t
      have b : Greylag.live C≤1 := by unfold Greylag.live;split <;> omega
      by_cases a : 2≤C.length
      · omega
      have u : Greylag.live C=C.length := by unfold Greylag.live;split <;> omega
      have y' := parent p t (fun i => exact_save (panel_sub p (crop_row _ _)) (project_twice t i))
      rw [Greylag.four] at y';omega
    rw [star_single k,singleton_row k]
    exact Nat.le_of_eq (by
      change save (sheet (Row C) high)=save (sheet C high)
      conv => rhs; rw [save,single k high rfl]
      omega)
  have e := low_price (panel_sub p (crop_row _ none))
  by_cases z : save (cut (firstBit C) none)=0
  · omega
  rw [low_child] at z ⊢
  change save (firstBit (crop none C))≤1 at e
  obtain ⟨w,k⟩ := (detected (panel_sub p (crop_row _ none))).mp (by omega)
  rw [←low_child] at k
  have : 1≤save (firstBit C) := Nat.le_trans (Nat.le_of_eq k.symm) (presence C (none,w))
  omega

end Ternary.Babbler
