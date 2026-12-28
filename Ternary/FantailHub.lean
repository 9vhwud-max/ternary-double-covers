import Ternary.FantailArea

/-! The row of a singleton meets each row twice. -/
namespace Ternary.Fantail
open Lower Chart
set_option maxHeartbeats 2770000
set_option maxRecDepth 4096

open Greylag Rosella Rufous
open scoped Classical
variable {I : Type} {B : (I → Side) → Prop} {i j k l : I}
  {X : List (I × Cut)} {u v : Cut}
/-- A singleton letter connects, by common words, to all four rows. -/
def Hub (B : Pool I) (i : I) (u : Cut) := ∀ v, ∃ x,
    Branch B i u x ∧ Branch B i v x

theorem hub_exists (h : Three B i) (g : Pin B i) : ∃ a : Fin 3, Hub B i (some a) := by
  obtain ⟨x,hx,a,t⟩ := g
  refine ⟨a,?_⟩
  intro u
  cases u with
  | none => exact ⟨x,⟨hx,by rw [t];exact one_mark _⟩,
      hx,(Rosella.star _).mpr ⟨a,t⟩⟩
  | some b =>
    obtain ⟨c,d,e⟩ := (by decide : ∀ a b : Fin 3, ∃ c, a≠c ∧ b≠c) a b
    obtain ⟨y,hy,w⟩ := h c
    exact ⟨y,⟨hy,by rw [w];exact (pair_mark _ _).mpr d⟩,
      hy,by rw [w];exact (pair_mark _ _).mpr e⟩

noncomputable def common_row (B : Pool I) (i j : I) (u v : Cut) :=
  Greylag.four (fun w => cell B i j u w * cell B i j v w)

theorem together (h : Hub B i u) (j : I) (v : Cut) : 2≤common_row B i j u v := by
  obtain ⟨x,hx,hy⟩ := h v
  rw [←edge_card (x j)]
  apply four_mono
  intro w
  unfold cell
  have r := exposure hx j w
  have s := exposure hy j w
  by_cases e : shows w (x j)=0
  · rw [e];exact Nat.zero_le _
  exact Nat.le_trans r (Nat.le_mul_of_pos_right _ (by omega))

theorem diagonal (B : Pool I) (i j : I) (u : Cut) :
    common_row B i j u u=row B i j u := by
  unfold common_row row span
  apply congrArg Greylag.four
  funext w;unfold cell
  have z : scan (Branch B i u) j w≤1 := le_one _
  rcases (show scan (Branch B i u) j w=0 ∨ scan (Branch B i u) j w=1 by omega)
    with e|e <;> rw [e] <;> decide

theorem anchor {a : Fin 3} (h : Hub B i (some a)) (j : I) :
    6+row B i j (some a)≤Greylag.four (common_row B i j (some a)) := by
  have b := together h j
  have e := diagonal B i j (some a)
  have h0 := b (some 0)
  have h1 := b (some 1)
  have h2 := b (some 2)
  have hs := b none
  unfold Greylag.four
  rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl|rfl|rfl <;> omega

end Ternary.Fantail
