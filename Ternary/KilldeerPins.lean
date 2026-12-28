import Ternary.KilldeerCharge

/-! Live parents transport the hole position. -/
namespace Ternary.Killdeer
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


theorem pin_live (h : Double L) (d : Slot L true s t j u)
    {x : Box 6} (p : x∈L) (q : live s t j x≠0)
    (m : ht x s u=1) (i : ht x t v=1) (n : ht x j w=1) :
    weak L s t j u v w=1 := by
  have a := term_cell p m i n (live s t j)
  obtain ⟨_,b,c⟩ := alternative h d v w
  unfold live at a
  rw [cell_add] at a
  unfold Kestrel.count at b c
  have := (live_case q).2
  unfold live at this
  have := (alternative h d v w).1
  omega

/-- Either the two parallel holes have the same transverse position
or one of them is on the marked transverse plane. -/
theorem dichotomy (h : Double L) (m : L.length=78) (d : Slot L true s t j u)
    (e : Slot L true s t j r) (f : Slot L true t j s v) (n : u≠r) :
    (∃ l z, weak L s t j u l z=1 ∧ weak L s t j r l z=1) ∨
    ∃ w, weak L s t j u v w=1 ∨ weak L s t j r v w=1 := by
  apply Classical.byContradiction
  intro no
  apply no_apart h m d e f n
  intro x p q
  obtain ⟨w,a⟩ := side_witness x j
  have k : ¬(ht x s u=1 ∧ ht x s r=1) := by
    intro ⟨i,g⟩
    obtain ⟨l,b⟩ := side_witness x t
    exact no (.inl ⟨l,w,pin_live h d p q i b a,pin_live h e p q g b a⟩)
  have z : ¬(ht x s u=1 ∧ ht x t v=1) := fun ⟨i,g⟩ =>
    no (.inr ⟨w,.inl (pin_live h d p q i g a)⟩)
  have y : ¬(ht x s r=1 ∧ ht x t v=1) := fun ⟨i,g⟩ =>
    no (.inr ⟨w,.inr (pin_live h e p q i g a)⟩)
  have := hit_cases x s u; have := hit_cases x s r; have := hit_cases x t v
  omega

theorem weak_flip (L : List (Box 6)) (s t j : I) (u v w : Letter) :
    weak L s t j u v w = weak L s j t u w v := by
  unfold Kestrel.weak Kestrel.count Kestrel.cell rk back
  have a : front s t j = front s j t := by funext x; unfold front; omega
  rw [a]
  simp only [Nat.mul_left_comm]

theorem unique_letter {F : Letter → Nat} (p : sum3 F=1)
    (a : F u=1) (b : F v=1) : u=v := by
  unfold sum3 at p
  rcases three_letters u with rfl|rfl|rfl <;> rcases three_letters v with rfl|rfl|rfl <;>
    first | rfl | omega

theorem unique_hole (h : Double L) (d : Slot L true s t j u)
    (k : weak L s t j u v w=1) (g : weak L s t j u l r=1) :
    v=l ∧ w=r := by
  let F := weak L s t j u
  have a : sum3 (fun i => sum3 (F i))=1 := one_hole h d
  have b (i z : Letter) (g : F i z=1) : sum3 (F i)=1 := by
    have p : sum3 (F i) ≤ 1 := by
      simp only [sum3] at a
      rcases three_letters i with rfl|rfl|rfl <;> unfold sum3 <;> omega
    unfold sum3 at p ⊢
    rcases three_letters z with rfl|rfl|rfl <;> omega
  have n := unique_letter a (b _ _ k) (b _ _ g)
  subst l
  exact ⟨rfl,unique_letter (b _ _ k) k g⟩

end Ternary.Killdeer
