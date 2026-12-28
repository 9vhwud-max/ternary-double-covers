import Ternary.CurassowEarn

/-! On a pair column the star saving exactly pays the excess live letter children. -/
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

theorem still_crop {s : Side} (h : ∀ b∈L, b.1=s) (u : Cut) :
    crop u L=if shows u s=1 then Row L else [] := by
  induction L with
  | nil => split <;> rfl
  | cons b L ih =>
    rw [crop,h b List.mem_cons_self,ih (fun c m => h c (List.mem_cons_of_mem _ m))]
    split <;> rfl

theorem fixed_le (z : ¬moves L) :
    Greylag.four (fun u => Greylag.live (crop u L))≤2*Greylag.live L := by
  by_cases e : L=[]
  · subst L;exact Nat.le_refl 0
  obtain ⟨b,m⟩ := List.exists_mem_of_ne_nil L e
  have s (c) (n : c∈L) : c.1=b.1 := Classical.byContradiction (fun x => z ⟨c,n,b,m,x⟩)
  have a (u) : Greylag.live (crop u L)≤shows u b.1 := by
    rw [still_crop s]
    split
    · unfold Greylag.live;split <;> omega
    exact Nat.zero_le _
  have q := four_mono a
  rw [faces] at q
  simpa [Greylag.live,e] using q

theorem equal_star (h : Panel L) (p : Twice L) (k : DoubleSide L) :
    2*Greylag.live L+save (cut (bit L) none)=
      Greylag.four (fun u => Greylag.live (crop u L)) := by
  refine Nat.le_antisymm (charge_free (even p) h k) ?_
  by_cases z : moves L
  · have r := earn h p k z
    obtain ⟨b,m,_⟩ := z
    have v := List.length_pos_of_mem m
    have one : Greylag.live L=1 := by simp [Greylag.live,Nat.ne_of_gt v]
    have u (a : Fin 3) : Greylag.live (crop (some a) L)≤1 := by
      unfold Greylag.live;split <;> decide
    have := u 0;have := u 1;have := u 2
    rw [r,Greylag.four,pair_nil k,one]
    have y : Greylag.live ([] : List (Box d))=0 := rfl
    omega
  exact Nat.le_trans (fixed_le z) (Nat.le_add_right _ _)

end Ternary.Curassow
