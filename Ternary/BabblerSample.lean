import Ternary.BabblerPhysical

/-! Four actual branch prices in the one-tag construction. -/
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

open Nene

theorem tag_zero (C) (m : C∈families) : ∃ v, Single C v := by
  have l : families.all (fun D => D.all (fun b => decide (zed b.1=1)))=true := by
    decide +kernel
  rcases fork (panels C m) with q|k
  · have y (b) (a : b∈C) : False := by
      have g : zed b.1=1 := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp l C m) b a)
      have := q b a;omega
    exact ⟨0,fun b a => (y b a).elim⟩
  exact k

theorem tag_price (C) (m : C∈families) :
    save (cut (bit C) none)=C.length-Greylag.live C := by
  obtain ⟨v,k⟩ := tag_zero C m
  have t : Twice C := all_twice mixed physical_groups m
  have b := exact_save (panel_sub (panels C m) (crop_row _ (some v))) (project_twice t v)
  rw [star_single k,singleton_row k]
  rw [singleton_row k] at b
  simp only [Greylag.live,Row,List.length_map] at b ⊢
  omega

theorem second_price : Railbird.base families (lower (fun C => mirror (bit C)) none)=7 := by
  have y : ∀ C∈families, DoubleSide (C.map turn) := by
    have e : families.all (fun C => (C.map turn).all (fun b => decide (zed b.1=0)))=true :=
      by decide +kernel
    intro C m b i;exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp e C m) b i)
  let g := fun C => cut (mirror (bit C)) none
  have x (C) (m : C∈families) : save (rowBit C)≤save (g C) := by
    have a : Strong (bit C) := ⟨_,panels C m,all_twice mixed physical_groups m,rfl⟩
    exact star_price (good_cut (.inl (mirror_strong a)) none)
  have f (C) (m : C∈families) : save (g C)≤1 := by
    have a : (turn (α:=Side))=reorder (firstTwo 1 0).read := rfl
    have s : Panel (C.map turn) := by
      rw [a];exact ordered_panels (firstTwo 1 0) panels _ (List.mem_map_of_mem m)
    unfold g;rw [turn_bit];exact free_price s (y C m)
  have v := total_le _ _ _ x
  have b := total_le _ _ _ f
  rw [total_const] at b
  have z : total families (fun C => save (rowBit C))=7 := private_price
  have l : families.length=7 := rfl
  change total families (fun C => save (g C))=7
  omega

def sample : Nat × Nat × Nat × Nat :=
  let v := fun C => mirror (bit C)
  (Railbird.base families bit+filler.length,
   Railbird.base families (lower bit none)+(crop none filler).length,
   Railbird.base families (lower v none)+(crop none (filler.map turn)).length,
   both families bit filler)

theorem example_prices : sample=(92,66,33,7) := by
  have t : Railbird.base families bit=23 := by
    have y : Railbird.base families bit=total families (fun C => C.length-Greylag.live C) := by
      unfold Railbird.base total
      apply congrArg List.sum
      refine List.map_congr_left ?_
      intro C m
      have q : Twice C := all_twice mixed physical_groups m
      have := exact_save (panels C m) q
      omega
    rw [y];decide +kernel
  have l : Railbird.base families (lower bit none)=23 := by
    have y : Railbird.base families (lower bit none)=total families (fun C => C.length-Greylag.live C) :=
      congrArg List.sum (List.map_congr_left tag_price)
    rw [y];decide +kernel
  have d : (crop none filler).length=43 ∧ (crop none (filler.map turn)).length=26 := by
    decide +kernel
  have b : both families bit filler=7 := by
    unfold both;rw [dominoes.2]
    exact private_price
  simp only [sample,t,dominoes.1,l,d.1,d.2,second_price,b]

end Ternary.Babbler
