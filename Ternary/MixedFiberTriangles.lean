import Ternary.MixedFiberMass
namespace Ternary.Active.Refine.Foot.Mixed
open Chart Lower SupportCode
attribute [local instance] eachCut

private def covered (Q : Window 5 → Bool) (x : Window 5) : Prop :=
  mask Q x = 1 → ∃ j : Fin 5, (∀ u, mask Q (put x j u) = 1) ∧ allAt j fast x = 6

set_option maxHeartbeats 3000000 in
private theorem coverU (x : Window 5) : covered U x := by
  refine every (covered U) ?_ x
  unfold covered
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem coverE (x : Window 5) : covered E x := by
  refine every (covered E) ?_ x
  unfold covered
  decide +kernel

theorem trianglesU (x : Window 5) (e : mask U x = 1) : ∃ j, Triangle B (mask U) x j := by
  unfold Triangle; rw [count_eq]; exact coverU x e

theorem trianglesE (x : Window 5) (e : mask E x = 1) : ∃ j, Triangle B (mask E) x j := by
  unfold Triangle; rw [count_eq]; exact coverE x e

end Ternary.Active.Refine.Foot.Mixed
