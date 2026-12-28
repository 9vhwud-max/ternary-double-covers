import Ternary.PotooTwo

/-! One unordered pair with its unused capacity reserved. -/
namespace Ternary.Potoo
open Lower Chart
set_option maxHeartbeats 2430000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara Kookaburra Cockatiel Bateleur Honeyeater
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

/-- Reserve the slack on a specified unordered pair while charging every blank.
The two axes need not themselves be blank. -/
theorem pair_bank {n : Nat} {A : List (Box n)} {r z : Fin n} (h : Double A) (rz : r≠z) :
    sumI (fun i => sumI (Hazel.tax A i))+Xij A r z≤
      C A 2+Hazel.tax A r z+Hazel.tax A z r := by
  let d := Xij A r z-(Hazel.tax A r z+Hazel.tax A z r)
  let p i j := (if i=r then 1 else 0)*(d*(if j=z then 1 else 0))
  let G i j := Hazel.tax A i j+p i j
  have e (i j) : G i j+G j i ≤ Xij A i j := by
    unfold G p
    by_cases x : i=r ∧ j=z
    · rcases x with ⟨rfl,rfl⟩
      have := Hazel.tax_pair h i j
      simp [rz.symm,d]; omega
    by_cases y : j=r ∧ i=z
    · rcases y with ⟨rfl,rfl⟩
      have := Hazel.tax_pair h j i
      simp [rz.symm,d,Xij_symm A i j]; omega
    have off (a b : Fin n) (ne : ¬(a=r ∧ b=z)) :
        (if a=r then 1 else 0)*(d*(if b=z then 1 else 0))=0 := by
      by_cases t : a=r
      · simp [show b≠z from fun q => ne ⟨t,q⟩]
      simp [t]
    rw [off i j x,off j i y,Nat.add_zero,Nat.add_zero]
    exact Hazel.tax_pair h i j
  have a := (Petrel.fund A (fun i => sumI (G i)) G (fun _ => Nat.le_refl _) e).1
  simp only [G,p,sumI_add,sumI_mul,sumI_delta,Nat.mul_one] at a
  have e₀ (x : Nat) : sumI (fun i => (if i=r then 1 else 0)*x)=x := by
    simp only [Nat.mul_comm _ x,sumI_mul,sumI_delta,Nat.mul_one]
  rw [e₀] at a
  unfold d at a
  omega

end Ternary.Potoo
