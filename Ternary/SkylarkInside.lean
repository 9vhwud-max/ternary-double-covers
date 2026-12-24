import Ternary.SkylarkTop

/-! Restrict the triple account to gaps between two noncentral axes. -/
namespace Ternary.Skylark
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis
variable {f : Fin d → Fin d}
open Wagtail Nuthatch

variable {A B : Fin d → Fin d → Fin d → Nat}

def trim (L : List (Box d)) (s : Fin d) (A : Fin d → Fin d → Fin d → Nat) (i j k : Fin d) :=
  if (s=k ∧ 0<Xij L i j) ∨ (s=i ∧ 0<Xij L j k) ∨ (s=j ∧ 0<Xij L i k)
    then 0 else A i j k

theorem six_trim (L : List (Box d)) (s : Fin d) (A : Fin d → Fin d → Fin d → Nat)
    (i j k : Fin d) : Six (trim L s A) i j k = trim L s (Six A) i j k := by
  unfold Six trim
  simp only [Xij_symm L k j, Xij_symm L k i, Xij_symm L j i]
  by_cases p : (s=k ∧ 0<Xij L i j) ∨ (s=i ∧ 0<Xij L j k) ∨ (s=j ∧ 0<Xij L i k) <;> grind

theorem trim_bill (s : Fin d)
    (h : ∀ i j k, 5*Six A i j k ≤ 5*Six B i j k + 24*size3 L i j k) :
    5*sumT (trim L s A) ≤ 5*sumT (trim L s B) + 4*sumT (premium L s) := by
  have b (i j k : Fin d) : 5*Six (trim L s A) i j k ≤
      5*Six (trim L s B) i j k + 24*premium L s i j k := by
    rw [six_trim,six_trim]
    unfold trim premium
    split
    · simp
    exact h i j k
  have p := monoT (F:=fun i j k => 5*Six (trim L s A) i j k)
    (G:=fun i j k => 5*Six (trim L s B) i j k + 24*premium L s i j k) b
  rw [Myrtle.addT,Myrtle.mulT,Myrtle.mulT,Myrtle.mulT,six_total,six_total] at p
  omega

theorem core_demand (s : Fin d)
    (h : ∀ {i k : Fin d}, i ≠ k → Xij L i k = 0 → want s i k ≤ sumI (fun j => A i j k)) :
    8*(d-1)*(d-2) ≤ plane (seen L s) + sumT (trim L s A) := by
  have t (i k : Fin d) :
      want s i k + 12*(base s i*base s k) ≤
        seen L s i k + sumI (fun j => trim L s A i j k) + 6*base s i + 6*base s k := by
    by_cases a : i=s
    · unfold want base; grind
    by_cases b : k=s
    · unfold want base; grind
    simp only [base,a,b,ite_false,Nat.mul_zero,Nat.add_zero]
    by_cases e : i=k
    · simp [want,e]
    by_cases q : Xij L i k = 0
    · simpa [seen,trim,Ne.symm a,Ne.symm b,q] using h e q
    simp [seen,q]
  have r := sumI_mono (fun i => sumI_mono (t i))
  have u : sumI (fun i => base s i*d) = d := by
    simp only [Nat.mul_comm _ d,sumI_mul,base_sum,Nat.mul_one]
  have e : plane (fun i k => sumI (fun j => trim L s A i j k)) =
      sumT (trim L s A) := (turnT (trim L s A)).symm
  have q := demand_sum s
  have z : 8*(d-1)*(d-2)+24*d = 8*d*d+16 := by
    by_cases v : 2 ≤ d
    · have m : d-1+1 = d := by omega
      have n : d-2+2 = d := by omega
      grind
    have w : d=1 := by have := s.isLt; omega
    rw [w]
  simp only [sumI_add,sumI_mul,p_one,base_sum,Nat.mul_one,u] at r
  unfold plane at q e ⊢
  rw [e] at r
  omega

end Ternary.Skylark
