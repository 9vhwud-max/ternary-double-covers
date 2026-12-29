import Ternary.HawkowlEscape

/-! Stability on an induced graph is sufficient for the packet lemma. -/
namespace Ternary.Hawkowl
open Lower Chart
set_option maxHeartbeats 3760000
set_option maxRecDepth 4096

open scoped Classical
open Torrentduck Shortwing Coalcrest
variable {d : Nat} {x : Window d} {s : Cut} {q : Window d}
variable {G R K : Window d → Prop}

def Stable (q : Window d) (G R : Window d → Prop) :=
  ∀ x y, Step q x y → G x → G y → R x → R y

theorem packet (h : Pin q R) (r : Stable q G R) : Packet (run q) G R := by
  refine ⟨?_,escape h⟩
  intro f a x v
  by_cases b : R x
  · rw [show mask R (run q f) x=run q f x by simp [mask,b]]
    apply depends
    intro y z
    by_cases m : G y
    · simp [mask,r _ _ z v m b]
    simp [mask,a y m]
  rw [show mask R (run q f) x=0 by simp [mask,b],← on_zero q x]
  apply depends
  intro y z
  by_cases m : G y
  · have c : ¬R y := fun t => b (r _ _ (reverse z) m v t)
    simp [mask,c]
  simp [mask,a y m]

theorem supported (h : ∀ x y, Step q x y → G x → K y)
    (f : Window d → Int) (p : Sparse f G) (x : Window d) (a : ¬K x) : run q f x=0 := by
  rw [← on_zero q x]
  exact depends _ _ (fun y z => p y (fun t => a (h _ _ (reverse z) t)))

end Ternary.Hawkowl
