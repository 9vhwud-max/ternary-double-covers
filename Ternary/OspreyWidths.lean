import Ternary.OspreyDiagonal

/-! Fixed-axis incidence, before summing the three-letter budgets. -/
namespace Ternary.Osprey
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Sora hiding gap
open Myrtle hiding premium
open Hazel Ibis Harrier Petrel

variable {A : List (Box 6)} {B : List (Box 5)} {s r i j k l : Fin 6} {o : Fin 6 → Z}
variable {v w : Z}

open Dipper
open Wagtail hiding packet

variable {d : Nat}

/-- Pair mass in all three letters, retaining the double count of each incident triple. -/
theorem widths (L : List (Box (d+1))) (i : Fin (d+1)) :
    sum3 (fun v => C (restrictList L i v) 2)+spoke L i =
      C L 2+sumI (fun j => sumI (size3 L i j)) := by
  let R (j k : Fin (d+1)) (b : Box (d+1)) :=
    if i≠j ∧ i≠k ∧ j≠k then cube i j k b else 0
  let T (b : Box (d+1)) (j : Fin (d+1)) :=
    if i≠j ∧ pairs b=3 ∧ wide b i=1 then wide b j else 0
  have e : size3 L i = fun j k => total L (R j k) := by
    funext j k; unfold size3
    split
    · next h => apply same; intro b _; simp [R,h]
    · next h => symm; apply vanish; intro b _; simp [R,h]
  have inner (b : Box (d+1)) (j : Fin (d+1)) : sumI (fun k => R j k b) = T b j := by
    by_cases h : i≠j ∧ pairs b=3 ∧ wide b i=1 ∧ wide b j=1
    · have a : (fun k => R j k b) = fun k => if k=i ∨ k=j then 0 else wide b k := by
        funext k
        have := wide_bit b k; unfold R cube; split <;> split <;> grind
      rw [a]
      have := without2 (wide b) h.1
      have : sumI (wide b) = pairs b := sumI_pairs b
      unfold T; rw [ite_eq_left (And.intro h.1 (And.intro h.2.1 h.2.2.1)),h.2.2.2]; omega
    · have a : (fun k => R j k b) = fun _ => 0 := by
        funext k; unfold R cube; grind
      rw [a,sumI_zero]; have := wide_bit b j; unfold T; split <;> grind
  have outer (b : Box (d+1)) : sumI (T b) = if pairs b=3 then 2*wide b i else 0 := by
    by_cases h : pairs b=3 ∧ wide b i=1
    · have a : T b = fun j => if j=i then 0 else wide b j := by
        funext j; unfold T; grind
      rw [a,ite_eq_left h.1]
      have := without (wide b) i
      have : sumI (wide b) = pairs b := sumI_pairs b
      omega
    · have a : T b = fun _ => 0 := by funext j; unfold T; grind
      rw [a,sumI_zero]; have := wide_bit b i; split <;> omega
  rw [per_axis,spoke,deg2,e]
  simp only [sumI_swap,inner,outer,C,←total_plus]
  apply same; intro b _
  rw [pairs_shrink b i]
  unfold wide; cases axis b i <;> simp [isPair] <;> grind

theorem rounds (H : Peak A s o) (i : Fin 6) : (row2 A i+spoke A i)%10=1 := by
  have eq (j k : Fin 6) : size3 A i j k=5*extra A i j k := by
    by_cases a : 0<size3 A i j k
    · unfold size3 at a
      split at a
      · next h =>
          have t := H.five h a
          rw [size3,ite_eq_left h,extra,ite_eq_left t,t.2.1]
      omega
    have := extra_cost A i j k; omega
  have g := widths A i
  have e (j) := funext (eq j)
  simp only [e,sumI_mul,H.c] at g
  have t := inc_even A i
  change row2 A i + spoke A i = 11 + 5*incidences A i at g
  obtain ⟨n,hn⟩ := Nat.dvd_of_mod_eq_zero t
  rw [g,hn,← Nat.mul_assoc,Nat.add_mul_mod_self_left]

end Ternary.Osprey
