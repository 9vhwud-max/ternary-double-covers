import Ternary.PotooBank

/-! Any edge between blanks costs two extra units when there are seven lines. -/
namespace Ternary.Potoo
open Lower Chart
set_option maxHeartbeats 2430000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara Kookaburra Cockatiel Bateleur Honeyeater
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem blank_charge {n : Nat} {A : List (Box n)} {r z : Fin n}
    (h : Double A) (a : C A 0=0) (b : C A 1=7) (rz : r≠z)
    (x : Xi A r=0) (y : Xi A z=0) :
    2*Myrtle.blanks A+Hazel.tax A r z+Hazel.tax A z r≤
       2*sumI (fun i => sumI (Hazel.tax A i)) := by
  have fixed (i j : Fin n) (u : Xi A i=0) (v : Xi A j=0) :
      2+Hazel.tax A i j≤2*sumI (Hazel.tax A i) := by
    have k := Hazel.tax_row h u
    have w := sumI_ge (Hazel.tax A i) j
    have q : Hazel.tax A i j=0 ∨ Hazel.tax A i j=2 := by
      simp only [Hazel.tax,u,v,ite_true]; split <;> omega
    omega
  have row (i : Fin n) :
      2*Myrtle.quiet A i+Hazel.tax A r z*(if i=r then 1 else 0)+
       Hazel.tax A z r*(if i=z then 1 else 0)≤2*sumI (Hazel.tax A i) := by
    by_cases ir : i=r
    · subst i
      simpa [Myrtle.quiet,x,rz] using fixed r z x y
    by_cases iz : i=z
    · subst i
      simpa [Myrtle.quiet,y,rz.symm] using fixed z r y x
    by_cases l : Xi A i=0
    · have := Hazel.tax_row h l
      simp [Myrtle.quiet,l,ir,iz]; omega
    simp [Myrtle.quiet,l,ir,iz]
  have := sumI_mono row
  rw [sumI_add,sumI_add,sumI_mul,sumI_mul,sumI_mul,sumI_delta,sumI_delta,
       Nat.mul_one,Nat.mul_one,sumI_mul] at this
  exact this

theorem blank_bound {n : Nat} {A : List (Box n)} {r z : Fin n}
    (h : Double A) (a : C A 0=0) (b : C A 1=7) (rz : r≠z)
    (x : Xi A r=0) (y : Xi A z=0) (p : Xij A r z≠0) :
    Myrtle.blanks A+2≤C A 2 := by
  have t := blank_charge h a b rz x y
  have k := pair_bank h rz
  have := Hazel.tax_pair h r z
  by_cases n₀ : 3≤Xij A r z
  · omega
  have l : ¬Hazel.shout A r z := fun w => n₀ (Hazel.shout_cost w y)
  have m : ¬Hazel.shout A z r := by
    intro w; have := Hazel.shout_cost w x; rw [Xij_symm] at this; omega
  have q : Xij A r z≠1 := by
    intro u
    have w (v : Letter) : Y A r z v=0 := by
      have := Y_ne_one h a r x z v; have := Y_cap A r z rz v; omega
    have := Y_sum A r z rz
    rw [sum3,w,w,w] at this; omega
  have e₀ : Hazel.tax A r z=0 := by simp [Hazel.tax,x,y,l]
  have e₁ : Hazel.tax A z r=0 := by simp [Hazel.tax,y,x,m]
  omega

end Ternary.Potoo
