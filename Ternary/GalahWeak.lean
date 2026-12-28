import Ternary.GalahHits

/-! Seventeen hits cannot supply three weak letters. -/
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

theorem weak_row (h : Double L) (rz : r≠z) (blank : ∀ i, i≠r → i≠z → Xi L i=0) :
    6*Wk L r≤Xi L z+2*Xij L r z+6*extras L r := by
  have p (i : I) : column L r i≤(Xi L z+2*Xij L r z)*(if i=z then 1 else 0)+
      6*extra L r i := by
    by_cases iz : i=z
    · subst i; rw [ite_eq_left rfl,Nat.mul_one]
      exact Nat.le_trans (column_cap L rz) (Nat.le_add_right _ _)
    rw [ite_eq_right iz,Nat.mul_zero,Nat.zero_add]
    by_cases ir : i=r
    · subst i; simp [column,sum3,weakHits,Myrtle.y_self]
    exact free_column h (Ne.symm ir) (blank i ir iz)
  have w := sumI_mono p
  rw [count_hits,sumI_add,sumI_mul,sumI_delta,Nat.mul_one,sumI_mul] at w
  exact w

theorem two_weak (F : Petrel.Twin L r z) :
    6*(Wk L r+Wk L z)+2*Xij L r z≤17 ∧ Wk L r+Wk L z≤2 := by
  have v := weak_row F.double F.rs F.blank
  have w := weak_row F.double F.rs.symm (fun i iz ir => F.blank i ir iz)
  rw [Xij_symm] at w
  have := F.two; have := F.three; have := fees F
  omega

theorem total_weak (F : Petrel.Twin L r z) : sumI (Wk L)≤2 := by
  have u (i : I) (ir : i≠r) (iz : i≠z) : Wk L i=0 :=
    Sheathbill.no_weak F.a (F.blank i ir iz)
  have p (i : I) : Wk L i=Wk L r*(if i=r then 1 else 0)+Wk L z*(if i=z then 1 else 0) := by
    by_cases a : i=r
    · subst i; simp [F.rs]
    by_cases b : i=z
    · subst i; simp [F.rs.symm]
    simp [u i a b,a,b]
  rw [funext p,sumI_add,sumI_mul,sumI_delta,sumI_mul,sumI_delta,Nat.mul_one,Nat.mul_one]
  exact (two_weak F).2

end Ternary.Galah
