import Ternary.SheathbillRear

/-! Spend the two unused units on the two hubs. -/
namespace Ternary.Galah
open Lower Chart
set_option maxHeartbeats 2470000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara Kookaburra Cockatiel Bateleur Honeyeater Potoo Jacamar Saddleback Sheathbill
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

variable {r z : I}

def extra (L : List (Box 6)) (r i : I) :=
  if Xi L i=0 then Xij L r i-2 else 0

def extras (L : List (Box 6)) (r : I) := sumI (extra L r)
noncomputable def taxes (L : List (Box 6)) := sumI (fun i => sumI (Hazel.tax L i))

theorem row_cost (F : Petrel.Twin L r z) (i : I) :
    2*Myrtle.quiet L i+extra L r i+extra L z i≤sumI (Hazel.tax L i) := by
  by_cases x : Xi L i=0
  · have p := Sora.sum_two_le (Hazel.tax L i) F.rs
    rw [show Hazel.tax L i r=Xij L i r by simp [Hazel.tax,x,F.two],
        show Hazel.tax L i z=Xij L i z by simp [Hazel.tax,x,F.three]] at p
    have := Petrel.pay_row F.double F.a F.b x
    simp only [Myrtle.quiet,extra,x,ite_true,Xij_symm L r i,Xij_symm L z i]; omega
  simp [Myrtle.quiet,extra,x]

theorem base8 (F : Petrel.Twin L r z) : sumI (fun i => 2*Myrtle.quiet L i)=8 := by
  have d (i : I) :
      2*Myrtle.quiet L i+2*(if i=r then 1 else 0)+2*(if i=z then 1 else 0)=2 := by
    by_cases a : i=r
    · subst i; simp [Myrtle.quiet,F.two,F.rs]
    by_cases b : i=z
    · subst i; simp [Myrtle.quiet,F.three,F.rs.symm]
    simp [Myrtle.quiet,F.blank i a b,a,b]
  have e := congrArg sumI (funext d)
  rw [sumI_add,sumI_add,sumI_mul 2 (fun i => if i=r then 1 else 0),
    sumI_mul 2 (fun i => if i=z then 1 else 0),sumI_delta,sumI_delta,Wagtail.p_one] at e
  omega

theorem fees (F : Petrel.Twin L r z) :
    8+extras L r+extras L z≤taxes L ∧ taxes L+Xij L r z≤10 ∧
    extras L r+extras L z+Xij L r z≤2 := by
  have h : 8+extras L r+extras L z≤taxes L := by
    have g := sumI_mono (row_cost F)
    rw [sumI_add,sumI_add,base8 F] at g; exact g
  have p : taxes L+Xij L r z≤10 := by
    have := Petrel.two_bank F.double F.rs (by rw [F.two]; decide) (by rw [F.three]; decide)
    rw [F.c] at this; exact this
  omega

end Ternary.Galah
