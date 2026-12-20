import Ternary.FiberPair

/-! A single witness attaining both five-axis bounds simultaneously. -/
namespace Ternary.FiberPair
open Lower Chart

namespace Example
def axes : Ax := [0,1,2,3,4]

def word (a b c d e : Fin 3) : W
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e

def boxes : Fam :=
  [word 2 2 2 2 2,
   word 2 1 1 1 1,
   word 1 2 0 2 1,
   word 1 2 2 1 0,
   word 0 2 0 1 2,
   word 2 0 1 1 1,
   word 0 2 1 2 0,
   word 2 2 0 0 0,
   word 0 2 2 0 1,
   word 1 2 1 0 2]

set_option maxHeartbeats 2000000 in
private theorem check :
    ∀ a b c d e : Fin 3,
      freq axes boxes (word a b c d e) = 0 ∨ freq axes boxes (word a b c d e) = 2 := by
  decide +kernel

theorem valid : Valid axes boxes := by
  intro x
  have eq : freq axes boxes x =
      freq axes boxes (word (x 0) (x 1) (x 2) (x 3) (x 4)) := by
    simp only [freq,axes,hitOn,word]
  rw [eq]
  exact check _ _ _ _ _

set_option maxHeartbeats 2000000 in
theorem counts : axes.map (line axes boxes) = [36,16,36,36,36] := by
  decide +kernel

end Example
open Example

/-- Both bounds are attained by the same list of ten boxes. -/
theorem sharp :
    axes.Nodup ∧ axes.length = 5 ∧ boxes.length = 10 ∧ Valid axes boxes ∧
    supportLines axes boxes = 160 ∧ supportSize axes boxes = 160 := by
  have hd : axes.Nodup := by decide
  refine ⟨hd,rfl,rfl,valid,?_,?_⟩
  · rw [supportLines_eq valid hd,full,total,counts]
    rfl
  · have h := twice_supportSize valid hd
    change 2*supportSize axes boxes = 320 at h
    omega

end Ternary.FiberPair
