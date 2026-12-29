import Ternary.PlumetailIsolate

/-! Injecting a set of windows into selected equations. -/
namespace Ternary.Plumetail
open Lower Chart
set_option maxHeartbeats 3900000
set_option maxRecDepth 4096

open scoped Classical
open Torrentduck Shortwing Coalcrest Hawkowl
variable {d : Nat} {x y : Window d} {q : Window d}
variable {G E R : Window d → Prop}
theorem sparse_boundary (q : Window d)
    (a : ∀ x, G x → ∃ R, R x ∧ Pin q R ∧ Agrees q G E R) :
    census 1 1 (ind G)≤census 1 1 (ind E) := by
  rw [← enum,← enum]
  apply Classical.byContradiction
  intro t
  obtain ⟨f,p,⟨x,b⟩,u⟩ := kernel (linear_run q)
    (List.filter_sublist.nodup (grid_nodup d)) (Nat.lt_of_not_ge t)
  have w : Sparse f G := by
    intro y z
    exact p y (by simp [z])
  have y (z) (j : E z) : run q f z=0 := u z (by simp [grid_mem z,j])
  have z : G x := Classical.byContradiction fun j => b (w x j)
  obtain ⟨R,l,k,r⟩ := a x z
  have i := isolate k r w y x
  exact b (by simpa [mask,l] using i)

def Near (q x y : Window d) : Prop := x=y ∨ Step q x y

def Reach (q : Window d) (G E R : Window d → Prop) (x : Window d) : Prop :=
  ¬E x ∧ ∃ y, Near q x y ∧ G y ∧ R y

theorem reach_here (a : ∀ z, G z → ¬E z) (u : G x) (v : R x) : Reach q G E R x :=
  ⟨a x u,x,.inl rfl,u,v⟩

end Ternary.Plumetail
