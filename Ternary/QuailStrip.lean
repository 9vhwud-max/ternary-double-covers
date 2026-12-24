import Ternary.QuailBill

/-! A transverse parity obstruction for columns divisible by three. -/
namespace Ternary.Quail
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora Myrtle Hazel

variable {d : Nat} {L : List (Box d)} {s i j k : Fin d} {o : Fin d → Z}
variable {n : Nat} {A : List (Box (n+1))}

theorem whole_even (H : Hub L s o) (ij : i ≠ j) (a : i ≠ s) (b : j ≠ s)
    (w : Z) (all : Y L j i w = Xij L i j) (v : Z) :
    Y L i j v % 2 = 0 := by
  rw [H.Y_pair ij.symm a,pair_flip j,← Sora.pair_total L ij] at all
  have p := point_even H.double ij v w
  rw [H.pair_face ij a b] at p
  have e : face L (pair i j) i j v w = freqAt L (pair i j) i v := by
    apply same; intro B hB
    have u := flawless (F:=fun x => pair i j x * touch x j w) (G:=pair i j)
      (fun x _ => mul_le_hit x j w _) all hB
    rw [Nat.mul_right_comm,u]
  rw [H.Y_pair ij b,← e]
  exact p

theorem small_letter (p : Z → Nat) (u : Nat)
    (q : sum3 p = 2*u)
    (t : ∀ w, p w % 3 = 0 ∧ p w ≤ 9 ∧ p w < u)
    (m : ∃ w, p w ≤ 3) : False := by
  have r := t 0; have a := t 1; have b := t 2
  obtain ⟨w,h⟩ := m
  rcases three w with rfl|rfl|rfl <;> unfold sum3 at q <;> omega

theorem incoming (H : Hub L s o) (ij : i ≠ j) (a : i ≠ s) (b : j ≠ s)
    (t : ∀ w, Y L j i w % 3 = 0 ∧ Y L j i w ≤ 9)
    (m : ∃ w, Y L j i w ≤ 3) : ¬ arrow L i j := by
  rintro ⟨v,hv⟩
  have e := Y_sum L j i ij.symm
  rw [H.rest i a,Xij_symm L j,Nat.zero_add] at e
  refine small_letter _ _ e (fun w => ⟨(t w).1,(t w).2,?_⟩) m
  have q := Y_cap L j i ij.symm w
  rw [H.rest i a,Xij_symm L j] at q
  have z : Y L j i w ≠ Xij L i j := by
    intro eq; have := whole_even H ij a b w eq v; omega
  omega

end Ternary.Quail
