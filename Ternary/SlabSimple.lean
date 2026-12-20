import Ternary.SlabMask

/-! Exterior activity depending on just one of the five interior
symbols makes every mixed inactive window eligible for the slab bound. -/
namespace Ternary.Active.Refine.Cascade
open Chart Lower
variable {d : Nat} {L : List (Box d)} {A : Fin d → Prop} {i : Fin d}

private theorem same_value (f : Window d → Nat) (x y : Window d)
    (h : ∀ j, axis x j ≠ axis y j → ∀ z u, f (put z j u) = f z) : f x = f y := by
  induction d with
  | zero => rfl
  | succ n ih =>
    have head : f x = f (y.1,x.2) := by
      by_cases p : x.1 = y.1
      · rw [←p]; rfl
      exact (h 0 p x y.1).symm
    exact head.trans (ih (fun t => f (y.1,t)) x.2 y.2
      (fun j p z u => h j.succ p (y.1,z) u))

theorem mixed_sub (L : List (Box d)) (A : Fin d → Prop) (x : Window d) :
    mixed L A x ≤ Y L A x := Nat.sub_le _ _

theorem simple_fixed (f : ∀ j, ¬A j → j ≠ i → ∀ x u, active L A (put x j u) = active L A x)
    (j : Fin d) (b : ¬A j) (ne : j ≠ i) (x : Window d) (u : Cut) :
    mixed L A (put x j u) = mixed L A x := by
  simp only [mixed,remaining,Y,key_fixed L A j b,f j b ne]

theorem simple_split (f : ∀ j, ¬A j → j ≠ i → ∀ x u, active L A (put x j u) = active L A x)
    (x : Window d) (m : mixed L A x ≠ 0) : ∃ u, Y L A (put x i u) = 0 := by
  obtain ⟨_,y,out,v⟩ := mixed_iff.mp m
  refine ⟨axis y i,?_⟩
  have e : active L A (put x i (axis y i)) = active L A y := by
    apply same_value
    intro j p
    have ne : j ≠ i := by
      intro eq
      subst j
      exact p (axis_put_self _ _ _)
    have b : ¬A j := fun a => p ((axis_put_other x i j _ ne.symm).trans (out j a).symm)
    exact f j b ne
  rw [Y,e,v]

theorem simple_mixed (cov : Double L) (five : size A = 5)
    (sink : ∀ i j, ¬A i → A j → ¬changes L i j) {i : Fin d} (a : ¬A i)
    (f : ∀ j, ¬A j → j ≠ i → ∀ x u, active L A (put x j u) = active L A x) :
    21 * census 1 1 (mixed L A) ≤ 16 * subtotal (mixed L A) (count L) :=
  slab_cost cov five sink a (mixed_sub L A) (simple_fixed f) (simple_split f)

end Ternary.Active.Refine.Cascade
