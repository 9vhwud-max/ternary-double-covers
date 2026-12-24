import Ternary.SoraCap

/-! Six permutations of the very same support, counted with repetitions. -/
namespace Ternary.Sora
open Lower Chart Joint
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {f : Fin d → Fin d}
variable {o : Fin d → Z} {b : Box d}

def sumT (F : Fin d → Fin d → Fin d → Nat) :=
  sumI fun i => sumI fun j => sumI fun k => F i j k

theorem monoT {F G : Fin d → Fin d → Fin d → Nat}
    (h : ∀ i j k, F i j k ≤ G i j k) : sumT F ≤ sumT G :=
  sumI_mono (fun i => sumI_mono (fun j => sumI_mono (fun k => h i j k)))

theorem turnT (F : Fin d → Fin d → Fin d → Nat) :
    sumT F = sumT (fun i j k => F i k j) := by
  unfold sumT; apply congrArg sumI; funext i; exact transpose (F i)

theorem swapT (F : Fin d → Fin d → Fin d → Nat) :
    sumT F = sumT (fun i j k => F j i k) :=
  transpose (fun i j => sumI (F i j))

theorem six_total (F : Fin d → Fin d → Fin d → Nat) :
    sumT (Six F) = 6 * sumT F := by
  have a := swapT F
  have b := turnT F
  have c := turnT (fun i j k => F j i k)
  have e := swapT (fun i j k => F i k j)
  have f := swapT (fun i j k => F k i j)
  suffices sumT (Six F) = sumT F + sumT (fun i j k => F j i k) +
      sumT (fun i j k => F i k j) + sumT (fun i j k => F k i j) +
      sumT (fun i j k => F j k i) + sumT (fun i j k => F k j i) by
    rw [this,← f,← c,← e,← b,← a]; omega
  simp only [sumT,Six,sumI_add]

private def pull (i j k : Fin d) (b : Box d) :=
  if i ≠ j ∧ i ≠ k ∧ j ≠ k then cube i j k b else 0

private def two (i j : Fin d) (b : Box d) :=
  if i ≠ j ∧ pairs b = 3 ∧ wide b i = 1 ∧ wide b j = 1 then 1 else 0

private theorem pull_sum (b : Box d) (i j : Fin d) :
    sumI (fun k => pull i j k b) = two i j b := by
  unfold two
  split
  · next a =>
      have p : (fun k => pull i j k b) = fun k => if k=i ∨ k=j then 0 else wide b k := by
        funext k
        unfold pull cube
        have := wide_bit b k; split <;> split <;> grind
      rw [p]
      have t := without2 (wide b) a.1
      have r : sumI (wide b) = pairs b := sumI_pairs b
      omega
  · next h =>
      have p : (fun k => pull i j k b) = fun _ => 0 := by
        funext k; unfold pull cube; grind
      rw [p,sumI_zero]

private theorem two_sum (b : Box d) (i : Fin d) :
    sumI (fun j => two i j b) = if pairs b = 3 then 2 * wide b i else 0 := by
  by_cases h : pairs b = 3 ∧ wide b i = 1
  · have e : (fun j => two i j b) = fun j => if j=i then 0 else wide b j := by
      funext j; have := wide_bit b j; unfold two; grind
    rw [e,ite_eq_left h.1]
    have := without (wide b) i
    have r : sumI (wide b) = pairs b := sumI_pairs b
    omega
  · have e : (fun j => two i j b) = fun _ => 0 := by
      funext j; unfold two; grind
    rw [e,sumI_zero]
    have := wide_bit b i; split <;> omega

private theorem pull_all (b : Box d) :
    sumT (fun i j k => pull i j k b) = 6 * (if pairs b = 3 then 1 else 0) := by
  simp only [sumT,pull_sum,two_sum]
  by_cases h : pairs b = 3
  · simp only [h,ite_true,sumI_mul]
    have r : sumI (wide b) = pairs b := sumI_pairs b
    omega
  · simp [h,sumI_zero]

theorem size_total (L : List (Box d)) : sumT (size3 L) = 6 * C L 3 := by
  have eq : size3 L = fun i j k => total L (pull i j k) := by
    funext i j k; unfold size3
    split
    · next h => apply same; intro b _; simp [pull,h]
    · next h => symm; apply vanish; intro b _; simp [pull,h]
  rw [eq]
  unfold sumT C
  simp only [sumI_swap,← total_scale]
  apply same; intro b _; exact pull_all b

end Ternary.Sora
