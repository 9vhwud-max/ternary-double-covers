import Ternary.CockatielTen

/-! Weighted degree four at every blank, in every dimension. -/
namespace Ternary.Bateleur
open Lower Chart
set_option maxHeartbeats 2410000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara Kookaburra Cockatiel
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

/-- At eight edges the tax on adjacent blanks is always symmetric.
No hypothesis on the total size is needed. -/
theorem partners {n : Nat} {A : List (Box n)} {r z p q : Fin n}
    (F : Petrel.Fork A r z) (x : Xi A p=0) (y : Xi A q=0) :
    Xij A p q=2*Hazel.tax A p q ∧ (Xij A p q=0 ∨ Xij A p q=4) := by
  classical
  have h := F.exact_edge p q
  simp only [Hazel.tax,x,y,ite_true] at h ⊢
  by_cases a : Hazel.shout A p q
  · have := Hazel.shout_cost a y
    rw [ite_eq_left a] at h ⊢
    split at h <;> omega
  rw [ite_eq_right a] at h ⊢
  by_cases b : Hazel.shout A q p
  · have t := Hazel.shout_cost b x
    rw [Xij_symm] at t
    rw [ite_eq_left b] at h; omega
  rw [ite_eq_right b] at h; omega

theorem degree_four {n : Nat} {A : List (Box n)} {r z p : Fin n}
    (F : Petrel.Fork A r z) (x : Xi A p=0) :
    sumI (Xij A p)+Xij A p r=4 := by
  have row (q : Fin n) :
      Xij A p q+Xij A p r*(if q=r then 1 else 0)=2*Hazel.tax A p q := by
    by_cases a : q=r
    · subst q
      simp [Hazel.tax,x,F.two]; omega
    rw [ite_eq_right a,Nat.mul_zero,Nat.add_zero]
    by_cases b : q=z
    · subst q; simp [Hazel.tax,x,F.three,(F.classes x).1]
    exact (partners F x (F.blank q a b)).1
  have w := congrArg sumI (funext row)
  rw [sumI_add,sumI_mul,sumI_delta,Nat.mul_one,sumI_mul,F.tight] at w
  simpa [Myrtle.quiet,x] using w

theorem edge_away {n : Nat} {A : List (Box n)} {r z p q : Fin n}
    (F : Petrel.Fork A r z) (x : p≠r) (y : q≠r) :
    Xij A p q=0 ∨ Xij A p q=4 := by
  by_cases a : p=z
  · subst p
    by_cases b : q=z
    · simp [Xij,b]
    rw [Xij_symm]
    exact Or.inl (F.classes (F.blank q y b)).1
  by_cases b : q=z
  · subst q; exact Or.inl (F.classes (F.blank p x a)).1
  exact (partners F (F.blank p x a) (F.blank q y b)).2

end Ternary.Bateleur
