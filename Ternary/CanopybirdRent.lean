import Ternary.CanopybirdTile

/-! Tiling the Boolean tests partitions both capacities and costs. -/
namespace Ternary.Canopybird
open Lower Chart
set_option maxHeartbeats 5100000
set_option maxRecDepth 5106

open Joint Gannet Nightjar
open scoped Classical
variable {d k : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}
open Skylarkfinch
variable {q : Panel d}

open Crimsonchat
open Hawkeagle

/-- This is not required to be a hierarchical partition. -/
def Tiling (P : List (Panel d)) :=
  ∀ m, total P (fun q => inside q m) = 1

variable {P : List (Panel d)}

theorem size_sum (P : List (Panel d)) :
    maskSum d (fun m => total P (fun q => inside q m)) =
      total P (fun q => 2^left q) := by
  induction P with
  | nil => simp [total]
  | cons q P ih =>
    simp only [total_cons,mask_add,area,ih]

theorem tiles (hP : Tiling P) : total P (fun q => 2^left q) = 2^d := by
  rw [← size_sum,funext hP,flat,Nat.one_mul]

theorem budget (hP : Tiling P) (L : List (Item d)) (r : Point d) :
    total P (fun q => rent L q r) = L.length := by
  induction L with
  | nil => change total P (fun _ => 0) = 0
           clear hP
           induction P <;> simp_all [total]
  | cons a L ih =>
    unfold rent at *
    simp only [total_cons]
    rw [total_plus,ih]
    have h : total P (fun q => anchor q r a) = 1 := hP (base r a.1)
    rw [h,List.length_cons,Nat.add_comm]

theorem underfull (hP : Tiling P) (r : Point d) (hl : L.length < 2^d) :
    ∃ q ∈ P, rent L q r < 2^left q := by
  apply Classical.byContradiction
  intro hn
  have h : ∀ q ∈ P, 2^left q ≤ rent L q r :=
    fun q hq => Nat.le_of_not_gt (fun k => hn ⟨q,hq,k⟩)
  have he := total_le _ _ _ h
  rw [tiles hP,budget hP] at he
  exact Nat.not_lt_of_le he hl

end Ternary.Canopybird
