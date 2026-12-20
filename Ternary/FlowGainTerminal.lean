import Ternary.FlowGainPool

/-! Cross-island compensation for arbitrary sizes of the other SCCs. -/
namespace Ternary.Active.Refine.Cascade.Flow
open Lower Chart Outer
open scoped Classical
variable {d : Nat} {L : List (Box d)} {A C : Fin d → Prop} {r : Fin d → Nat}
  {i j : Fin d} {x : Window d} {K : Window d → Nat}

theorem terminal (cov : Double L) (five : size A = 5) (n : Two L A C)
    (o : Ordered L A C r) (tied : ∀ i j, ¬ A i → ¬ A j → rank L i = rank L j)
    (sink : ∀ i j, ¬ A i → A j → ¬ changes L i j) :
    182547 * 2^d ≤ 182272 * L.length ∧
    ∀ U, (∀ x, U x ≤ 1) → subtotal U (count L) ≤ subtotal U (fun _ => 1) →
      182272 * (subtotal U (fun _ => 1) - subtotal U (count L)) + 275 * 4^d ≤
        182272 * (subtotal (outside U) (count L) - subtotal (outside U) (fun _ => 1)) := by
  apply settle (B:=fun _ => 0) (r:=r) cov n five (sink_guard cov tied sink)
  have z : penalty L A (fun _ => 0) w = fun _ => 0 := by funext; simp [penalty]
  simp [z,pool,subtotal,no_toll o,census_const]

theorem universal (cov : Double L)
    (tied : ∀ i j, ¬ A i → ¬ A j → rank L i = rank L j) :
    Guard L A (occupied L) := by
  intro x z keep
  have a : Y L A x = 1 := by simpa [Keep,occupied,z] using keep
  obtain ⟨i,s,e⟩ := starred cov z
  have off := Y_eq.mp a
  have v : ¬A i := fun p => off ⟨i,p,e⟩
  refine ⟨i,v,s,⟨⟨e,?_⟩,axis x i,by rw [put_back,z]⟩,?_⟩
  · intro j o; exact Nat.le_of_eq (tied i j v (fun p => off ⟨j,p,o⟩))
  intro u
  cases u with
  | none => rw [←s,put_back]; exact keep
  | some u =>
    have q := odd_unique cov i x e
    have t : put x i none = x := by rw [←s,put_back]
    have g : emptyAt L x = 1 := by simp [emptyAt,z]
    simp only [allAt,sum3,sum4,t,g] at q
    have nil : emptyAt L (put x i (some u)) = 0 := by
      rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;> omega
    have nz : count L (put x i (some u)) ≠ 0 := by intro h; simp [emptyAt,h] at nil
    simp [Keep,occupied,nz]

end Ternary.Active.Refine.Cascade.Flow
