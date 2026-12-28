import Ternary.SheathbillBudget

/-! The five-line axis exhausts the ten-pair fund. -/
namespace Ternary.Sheathbill
open Lower Chart
set_option maxHeartbeats 2460000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara Kookaburra Cockatiel Bateleur Honeyeater Potoo Jacamar Saddleback
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

variable {r z : I}

structure Solo (L : List (Box 6)) (z : I) : Prop where
  double : Double L
  a : C L 0=0
  b : C L 1=5
  c : C L 2=10
  five : Xi L z=5

theorem Solo.blank (F : Solo L z) (i : I) (x : i≠z) : Xi L i=0 := by
  have r := Sora.sum_two_le (Xi L) x
  rw [sum_Xi,F.b,F.five] at r; omega

theorem Solo.shape (F : Solo L z) (i : I) : Xi L i=0 ∨ Xi L i=5 := by
  by_cases q : i=z
  · subst i; exact .inr F.five
  exact .inl (F.blank i q)

theorem Solo.tight (F : Solo L z) :
    (∀ i, sumI (Hazel.tax L i)=2*Myrtle.quiet L i) ∧
    ∀ i j, Xij L i j=Hazel.tax L i j+Hazel.tax L j i := by
  have r (j : I) : 2*Myrtle.quiet L j≤sumI (Hazel.tax L j) := by
    by_cases t : j=z
    · simp [t,Myrtle.quiet,F.five]
    rw [Myrtle.quiet,ite_eq_left (F.blank j t)]
    exact Petrel.pay_row F.double F.a F.b (F.blank j t)
  have d (j : I) : 2*Myrtle.quiet L j+2*(if j=z then 1 else 0)=2 := by
    by_cases t : j=z
    · simp [t,Myrtle.quiet,F.five]
    simp [Myrtle.quiet,F.blank j t,t]
  have e := congrArg sumI (funext d)
  rw [sumI_add,sumI_mul 2 (fun j => if j=z then 1 else 0),sumI_delta,Wagtail.p_one] at e
  exact (Petrel.fund L (fun j => 2*Myrtle.quiet L j) (Hazel.tax L) r
    (Hazel.tax_pair F.double)).2 (by rw [F.c]; omega)

theorem Solo.pair (F : Solo L z) (x : Xi L i=0) (y : Xi L j=0) :
    Xij L i j=2*Hazel.tax L i j ∧ (Xij L i j=0 ∨ Xij L i j=4) := by
  classical
  have h := F.tight.2 i j
  simp only [Hazel.tax,x,y,ite_true] at h ⊢
  by_cases a : Hazel.shout L i j
  · have := Hazel.shout_cost a y
    rw [ite_eq_left a] at h ⊢
    split at h <;> omega
  rw [ite_eq_right a] at h ⊢
  by_cases b : Hazel.shout L j i
  · have t := Hazel.shout_cost b x
    rw [Xij_symm] at t
    rw [ite_eq_left b] at h; omega
  rw [ite_eq_right b] at h; omega

theorem Solo.cap (F : Solo L z) (x : Xi L i=0) : nPair L i 2≤4 := by
  have r (j : I) : Xij L i j≤2*Hazel.tax L i j := by
    by_cases a : j=z
    · subst j; simp [Hazel.tax,x,F.five]; omega
    exact Nat.le_of_eq (F.pair x (F.blank j a)).1
  have w := sumI_mono r
  rw [sumI_mul,F.tight.1,Myrtle.quiet,ite_eq_left x] at w
  rw [Kingbird.two_deg]
  unfold Zinc.deg; omega

end Ternary.Sheathbill
