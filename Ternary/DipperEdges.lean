import Ternary.DipperLayout

/-! Across the three letters, each new edge has either zero or ten hits. -/
namespace Ternary.Dipper
open Lower Chart
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

open Joint hiding row
open Sora hiding gap
open Myrtle hiding premium
open Hazel Ibis Harrier Petrel

variable {A : List (Box 6)} {B : List (Box 5)} {s r i j k l : Fin 6} {o : Fin 6 → Z}
variable {v w : Z}

theorem Peak.fixed (H : Peak A s o) (D : Distinct i j k) (z : 0<Xij A j k) :
    sum3 (edge A i j k)=Xij A j k := by
  rw [edge_sum A D]
  by_cases e : count A i j k=0
  · rw [e,Nat.mul_zero,Nat.add_zero]
  have := (H.five D (by omega)).1.c; omega

theorem Peak.free_edge (H : Peak A s o) (D : Distinct i j k) (z : Xij A j k=0) :
    Fresh (edge A i j k) := by
  by_cases e : count A i j k=0
  · have q := edge_sum A D
    rw [e,z] at q
    exact .inl ⟨q,fun v => Nat.eq_zero_of_le_zero (Nat.le_trans (sum3ge (edge A i j k) v)
      (Nat.le_of_eq q))⟩
  have F := H.five D (by omega)
  right; constructor
  · rw [edge_sum A D,z,F.2.1]
  · rw [edge_eq A D z]; exact packet_range H.toHub F

theorem Arms.alone (H : Arms A s r o) (mn : 0<Xij A i j) (D : Distinct i j k)
    (v : Z) : edge A i j k v=0 := by
  have t := H.unique (i:=j) (j:=i) (by rw [Xij_symm]; exact mn) D.2.1.symm
  have z : count A i j k=0 := by
    by_cases q : count A i j k=0
    · exact q
    have := (H.five D (by omega)).1.a; omega
  have := edge_sum A D
  have := sum3ge (edge A i j k) v
  omega

variable {a b : Fin 6}

theorem Layout.clear (D : Layout A i j k l a b) (H : Arms A s r o) :
    Xij A k a=0 ∧ Xij A k b=0 ∧ Xij A l a=0 ∧ Xij A l b=0 := by
  have u : 0<Xij A l k := by rw [Xij_symm]; exact D.left
  exact ⟨H.unique D.left D.lr.symm,H.unique D.left D.ls.symm,
    H.unique u D.kr.symm,H.unique u D.ks.symm⟩

theorem Layout.fresh (D : Layout A i j k l a b) (H : Arms A s r o) :
    Fresh (edge A i k a) ∧ Fresh (edge A i k b) ∧
    Fresh (edge A i l a) ∧ Fresh (edge A i l b) := by
  obtain ⟨x,y,z,w⟩ := D.clear H
  exact ⟨H.free_edge ⟨D.ik,D.ir,D.kr⟩ x,H.free_edge ⟨D.ik,D.is',D.ks⟩ y,
    H.free_edge ⟨D.il,D.ir,D.lr⟩ z,H.free_edge ⟨D.il,D.is',D.ls⟩ w⟩

end Ternary.Dipper
