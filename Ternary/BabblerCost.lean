import Ternary.BabblerTrio

/-! Lifting any special row through a high signal costs at least five. -/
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

theorem open_slot {f : Signal 3} (g : LegalBit f) (s : Special f) :
    ∃ i : Fin 3, OpenAxis f i := by
  obtain ⟨C,p,y⟩ := g.resolve_left s.1
  obtain ⟨z,h,l⟩ := s.2
  subst f
  apply Classical.byContradiction
  intro k
  have v (i : Fin 3) : ∃ t : Side, ∀ _ : Unit, ∀ w, firstBit C w=1 → shows (axis w i) t=1 := by
    obtain ⟨t,q⟩ := closed_axis (f:=firstBit C) (j:=i) (fun r => k ⟨i,r⟩)
    exact ⟨t,fun _ => q⟩
  obtain ⟨b,u⟩ := make_mask (fun _ : Unit => firstBit C) v
  have m (w) : firstBit C w≤firstBit [b] w := by
    have := digit C w
    by_cases e : firstBit C w=1
    · change firstBit C w≤mark w b
      rw [e,u () w e];decide
    omega
  have := sum_mono z m
  have := Nene.atom_price b z
  omega

theorem high_parent {f : Signal 4} (g : Strong f) (s : Special (cut f none)) :
    5≤save f := by
  obtain ⟨i,o⟩ := open_slot (good_cut (.inl g) _) s
  obtain ⟨C,h,t,rfl⟩ := g
  rcases fork h with q|⟨v,k⟩
  · rw [star_pair q] at o
    have := Raven.length_six (broad_star (even t) q o)
    have := exact_save h t
    have : Greylag.live C≤1 := by unfold Greylag.live;split <;> omega
    omega
  apply False.elim;apply s.1
  exact ⟨_,panel_sub h (crop_row _ _),project_twice t v,star_single k⟩

end Ternary.Babbler
