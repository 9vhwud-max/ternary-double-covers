import Ternary.FlyrobinExact

/-! Choose the signed letter independently for every actual projected box. -/
namespace Ternary.Pettybird
open Lower Chart
set_option maxHeartbeats 5220000
set_option maxRecDepth 5226

open Joint Gannet Nightjar
open scoped Classical
variable {d k : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}
open Skylarkfinch Crimsonchat Hawkeagle Graywing Quelea Whiteface Forestfinch
variable {v w : Fin 3}
open Antbird
open Dovesong
open Verdin
open Fourspot
open Flyrobin

theorem arm_limit {c : Tail i} (hc : copiesAt L i c = 1) (ht : spans L i c = 4)
    (v : Fin 3) : tone L i v c ≠ 2 := by
  obtain ⟨a,_,_,he⟩ := once hc
  have hw : price a * (cell 0 (axis a.1 i) false + cell 1 (axis a.1 i) false +
      cell 2 (axis a.1 i) false) = 4 := by
    unfold spans at ht
    rw [he,he,he] at ht
    unfold val at ht
    rw [Int.mul_add,Int.mul_add]
    exact ht
  have hn (s : Side) :
      cell 0 s false + cell 1 s false + cell 2 s false ≤ 2 ∧
      (cell v s false = 0 ∨ cell v s false = 1) := by
    cases s <;> rename_i x <;> revert v x <;> decide
  have ha := hn (axis a.1 i)
  rw [complement,he,ht,val]
  have hu : price a = 2 := by
    unfold price at hw ⊢
    split at hw
    · next e => exact ite_eq_left e
    · rw [Int.one_mul] at hw
      omega
  rw [hu]
  omega

def Selects (L : List (Item d)) (i : Fin d) (f : Tail i → Fin 3) :=
  Exact (rows L i) (fun c => tone L i (f c) c)

theorem switch (h : Covers L) (hf : Below d) (i : Fin d) (f : Tail i → Fin 3)
    (he : Selects L i f) (hc : ∀ c ∈ rows L i, 0 ≤ tone L i (f c) c) :
    2^d ≤ L.length := by
  apply two_for_one h hf i (fun c => level L i (f c) c) (fun c => tone L i (f c) c)
  · intro c
    rw [complement]
    omega
  · exact fun c _ => unsigned _ _ _ _
  · exact hc
  · exact he
  exact fun c _ hu ht => arm_limit hu ht _

end Ternary.Pettybird
