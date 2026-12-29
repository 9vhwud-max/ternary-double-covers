import Ternary.FrogmouthCriterion

/-! It suffices to commute off the charged boundary. -/
namespace Ternary.Plumetail
open Lower Chart
set_option maxHeartbeats 3900000
set_option maxRecDepth 4096

open scoped Classical
open Torrentduck Shortwing Coalcrest Hawkowl
variable {d : Nat} {x y : Window d} {q : Window d}
variable {G E R : Window d → Prop}
def Agrees (q : Window d) (G E R : Window d → Prop) : Prop :=
  ∀ x, ¬E x → ∀ y, Step q x y → G y → (R y ↔ R x)

theorem commute (r : Agrees q G E R) (f : Window d → Int) (p : Sparse f G)
    (x : Window d) (v : ¬E x) : run q (mask R f) x=mask R (run q f) x := by
  by_cases b : R x
  · rw [show mask R (run q f) x=run q f x by simp [mask,b]]
    apply depends
    intro y z
    by_cases m : G y
    · simp [mask,(r _ v _ z m).mpr b]
    simp [mask,p y m]
  rw [show mask R (run q f) x=0 by simp [mask,b],← on_zero q x]
  apply depends
  intro y z
  by_cases m : G y
  · have c : ¬R y := fun t => b ((r _ v _ z m).mp t)
    simp [mask,c]
  simp [mask,p y m]

theorem isolate (b : Pin q R) (r : Agrees q G E R) {f} (p : Sparse f G)
    (s : ∀ x, E x → run q f x=0) : ∀ y, mask R f y=0 := by
  let g := mask R f
  have z : dot (grid d) g (fun x => g x-f x)=0 := by
    apply dot_zero
    intro x
    unfold g mask
    split <;> simp
  have l : run q (fun x => g x-f x)=fun y => run q g y-run q f y := by
    funext y
    simpa only [Int.neg_mul,Int.one_mul,Int.sub_eq_add_neg] using linear_run q 1 (-1) g f y
  have m := orth q _ _ z
  rw [l] at m
  have u (x) : run q g x=0 ∨ run q g x=run q f x ∨ run q f x=0 := by
    by_cases v : E x
    · exact .inr (.inr (s x v))
    unfold g
    rw [commute r f p _ v,mask]
    split <;> simp
  refine escape b g (fun x v => by simp [g,mask,v]) ?_
  intro x v
  by_cases e : E x
  · exact vanished u m (grid_mem x) (s x e)
  exact (commute r f p _ e).trans (by simp [mask,v])

end Ternary.Plumetail
