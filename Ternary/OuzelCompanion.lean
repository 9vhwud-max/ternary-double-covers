import Ternary.OuzelTransfer

/-! Light pairs need a common triple; arbitrary ambient dimension. -/
namespace Ternary.Ouzel
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Godwit Rail

variable {d : Nat} {L : List (Box d)} {F G : Box d → Nat} {i j k l : Fin d}
variable {v w u : Z} {b : Box d}

def degree2 (L : List (Box d)) (i : Fin d) := sumI (Xij L i)

theorem companion (h : Double L) (ik : i≠k) (z : Xij L i k=0)
    (low : 3*C L 0+6*C L 1+4*(degree2 L i+degree2 L k)<54) :
    ∃ j, Distinct i j k ∧ 0<count L i j k := by
  apply Classical.byContradiction; intro a
  let B (j : Fin d) := if j=i ∨ j=k then 0 else Xi L j
  have u (j : Fin d) : 3*Finch.allowance L i j k ≤ B j+2*Xij L i j+2*Xij L k j := by
    unfold Finch.allowance
    split
    · next e =>
      have w : count L i j k=0 := by
        by_cases q : count L i j k=0
        · exact q
        exact False.elim (a ⟨j,e,by omega⟩)
      have r : B j=Xi L j := ite_eq_right (fun p => Or.elim p e.1.symm e.2.2)
      rw [r,w,Xij_symm L j k]; omega
    · omega
  have b : sumI B+Xi L i+Xi L k=C L 1 := (without2 (Xi L) ik).trans (sum_Xi L)
  have y := sumI_mono u
  simp only [sumI_add,sumI_mul] at y
  have m := Finch.pair_budget h ik
  unfold degree2 at low
  omega

theorem degree_unique {n : Nat} (p : Xij L i j=n)
    (rest : ∀ k, k≠j → Xij L i k=0) : degree2 L i=n := by
  have a (k) : Xij L i k=n*(if k=j then 1 else 0) := by
    by_cases e : k=j
    · simp [e,p]
    simp [e,rest k e]
  unfold degree2
  rw [funext a,sumI_mul,sumI_delta,Nat.mul_one]

theorem lit {a c : Fin d} (p : ∃ v w, face L F a c v w%2=1) : 0<area L F a c := by
  obtain ⟨v,w,e⟩ := p
  have q : face L F a c v w%2≤dots2 L F a c v :=
    sum3ge (fun u => face L F a c v u%2) w
  have r : dots2 L F a c v≤area L F a c := sum3ge _ v
  omega

theorem five_way (h : Double L) (a : Early L) (p : Five L i j k) :
    FiveWay L (cube i j k) i j k := by
  refine ⟨a.sheet h ⟨p.1.ij,p.1.ik,p.1.jk⟩,p.2.1,lit ?_,lit p.2.2.1,lit ?_⟩
  · rw [cube23 i j k]; exact p.2.2.2.2
  · rw [cube12 i j k]; exact p.2.2.2.1

end Ternary.Ouzel
