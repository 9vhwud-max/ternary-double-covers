import Ternary.TattlerPrice

/-! A unit of surplus forces either a flat column or three pure-leading letters. -/
namespace Ternary.Tattler
open Lower Chart
set_option maxHeartbeats 2610000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag
open DawnMix
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
open Bulbul Rosefinch

def Thin (B P : List (Box (d+1))) := B.length+P.length≤2^(d+1)+1

theorem unit_step (h : Mixed B P) (c : Clean B) (k : Thin B P) (a : B≠[]) :
    (∀ v, cost (some v) B P ≤ 2^d+1) ∧
      (Three B → crop none B=[]) ∧ (¬Three B → flat B) := by
  have t := sum_cost B P
  have x := cost_at h c 0
  have y := cost_at h c 1
  have z := cost_at h c 2
  obtain ⟨u,g⟩ := star_price h c
  have l := crop_live B
  have m : live B=1 := by simp [live,a]
  have b (u : Cut) : live (crop u B)≤1 := by unfold live;split <;> decide
  have b0 := b (some 0)
  have b1 := b (some 1)
  have b2 := b (some 2)
  have e := b none
  simp only [Greylag.four] at t l
  unfold Thin at k
  rw [Nat.pow_succ] at k
  by_cases i : Three B
  · have w (v : Fin 3) : live (crop (some v) B)=1 := by
      obtain ⟨b,hb,_⟩ := all_letters i c v
      unfold live
      have q := List.length_pos_of_mem hb
      split <;> omega
    have d0 := w 0
    have d1 := w 1
    have d2 := w 2
    refine ⟨?_,?_,fun f => (f i).elim⟩
    · intro v
      rcases (by decide : ∀ v : Fin 3, v=0 ∨ v=1 ∨ v=2) v with rfl|rfl|rfl <;> omega
    · intro _
      have j : live (crop none B)=0 := by omega
      simpa [live] using j
  have v := g i
  refine ⟨?_,fun j => (i j).elim,?_⟩
  · intro r
    rcases (by decide : ∀ r : Fin 3, r=0 ∨ r=1 ∨ r=2) r with rfl|rfl|rfl <;> omega
  intro _
  apply Classical.byContradiction
  intro n
  have j := crop_vary n
  simp only [Greylag.four] at j
  omega

end Ternary.Tattler
