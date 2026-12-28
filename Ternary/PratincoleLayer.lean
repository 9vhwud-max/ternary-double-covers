import Ternary.PratincoleMail

/-! Charge one private region per varying group and one common region. -/
namespace Ternary.Pratincole
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}


def Desk (V : List (List (Box (j+1)))) (U : Region j) :=
  ∀ C∈V, ∃ Y : Region j, bill Y ≤ 1 ∧ ∀ w, Triple C w → U w ∨ Y w

def Share : {d : Nat} → List (List (Box d)) → Prop
  | 0, _ => True
  | _d+1, V => (∃ U, bill U ≤ 1 ∧ Desk V U) ∧ Share (strip V)

def display (V : List (List (Box (j+1)))) (U : Region j) : Region j :=
  fun w => U w ∨ ∃ C∈V, Triple C w

theorem layer {U : Region j} (h : Desk V U) :
    2*groups V+bill (display V U) ≤
    Greylag.four (fun u => groups (descend u V))+bill U := by
  rw [group_sum]
  unfold groups
  induction V with
  | nil =>
    have : display [] U=U := by funext w; simp [display]
    rw [this]
    exact Nat.le_refl _
  | cons B V ih =>
    obtain ⟨Y,hy,hp⟩ := h B List.mem_cons_self
    have hi := ih (fun C hc => h C (List.mem_cons_of_mem _ hc))
    rw [total_cons,total_cons]
    by_cases ht : ∃ w, Triple B w
    · obtain ⟨w,hw⟩ := ht
      have := three_children hw
      have hl : bill (display (B::V) U) ≤ bill (display V U)+bill Y := by
        refine Nat.le_trans (restrict ?_) add
        rintro x (hx|⟨C,hc,ht⟩)
        · exact .inl (.inl hx)
        rcases List.mem_cons.mp hc with e|e
        · subst C
          exact (hp x ht).elim (fun h => .inl (.inl h)) .inr
        exact .inl (.inr ⟨C,e,ht⟩)
      omega
    have hl : bill (display (B::V) U) ≤ bill (display V U) := by
      apply restrict
      rintro x (hx|⟨C,hc,ht'⟩)
      · exact .inl hx
      rcases List.mem_cons.mp hc with e|e
      · subst C; exact False.elim (ht ⟨x,ht'⟩)
      exact .inr ⟨C,e,ht'⟩
    have := crop_live B
    omega

end Ternary.Pratincole
