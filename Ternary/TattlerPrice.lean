import Ternary.BulbulSharp

/-! Paying the active star child with or without three colours. -/
namespace Ternary.Tattler
open Lower Chart
set_option maxHeartbeats 2610000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag
open DawnMix
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
open Bulbul Rosefinch

/-- Mixed covers survive a letter cut, with all occurrence identities retained. -/
theorem mixed_at (h : Mixed B P) (v : Fin 3) :
    Mixed (crop (some v) B) (crop (some v) P) := by
  intro x
  rw [Goldcrest.project_tally,Goldcrest.project_tally]
  exact h _

def cost (u : Cut) (B P : List (Box (d+1))) :=
  (crop u B).length + (crop u P).length

theorem sum_cost (B P : List (Box (d+1))) :
    Greylag.four (fun u => cost u B P)=2*(B.length+P.length) :=
  Greenshank.four_cost B P

theorem cost_at (h : Mixed B P) (c : Clean B) (v : Fin 3) :
    2^d + live (crop (some v) B) ≤ cost (some v) B P :=
  Bulbul.strict (mixed_at h v) (c.2 _)

theorem crop_join (u : Cut) (B P : List (Box (d+1))) :
    crop u (B++P)=crop u B ++ crop u P := by
  induction B with
  | nil => rfl
  | cons b B ih => simp only [List.cons_append,crop,ih];split <;> rfl

theorem star_price (h : Mixed B P) (c : Clean B) :
    2^d + live (crop none B) ≤ cost none B P + 1 ∧
    (¬Three B → 2^d + live (crop none B) ≤ cost none B P) := by
  have p := even (mixed_even h)
  have t := mixed_back h
  have a := even_crop p none
  have b := c.2 none
  have f := live_price a b (star1 p t c) (by decide)
  have y := small (crop none B) 1
  simp only [crop_join,List.length_append,crop,List.length_nil] at f
  unfold cost
  constructor
  · omega
  intro z
  have k := live_price a b (star0 p t z) (by decide)
  have v := small (crop none B) 0
  simp only [crop_join,List.length_append,crop,List.length_nil] at k
  omega

end Ternary.Tattler
