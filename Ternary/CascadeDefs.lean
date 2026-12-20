import Ternary.Cascade
import Ternary.FootCore

namespace Ternary.Active.Refine.Cascade
open Chart Lower
variable {d : Nat}

noncomputable def h (A : Fin d → Prop) (x : Window d) := by
  classical
  exact sumI (fun i => if ¬A i ∧ axis x i = none then 1 else 0)

noncomputable def k (A : Fin d → Prop) (b : Box d) := by
  classical
  exact sumI (fun i => if ¬A i then 1-isPair (axis b i) else 0)

noncomputable def size (A : Fin d → Prop) := by
  classical
  exact sumI (fun i => if ¬A i then 1 else 0)

noncomputable def Y (L : List (Box d)) (A : Fin d → Prop) (x : Window d) :=
  1 - active L A x

/-- A patch at a hole discards that assignment. A patch at a positive
window allows it to receive assignments even when the exterior is active. -/
noncomputable def Keep (L : List (Box d)) (A : Fin d → Prop)
    (B : Window d → Nat) (x : Window d) :=
  if B x = 0 then Y L A x else occupied L x

noncomputable def Outer (L : List (Box d)) (A : Fin d → Prop)
    (B : Window d → Nat) (x : Window d) :=
  if B x = 0 then active L A x else emptyAt L x

noncomputable def penalty (L : List (Box d)) (A : Fin d → Prop)
    (B : Window d → Nat) (w : Nat → Nat) (x : Window d) :=
  if B x = 0 then 0 else
    18*w (h A x)*Y L A x*emptyAt L x + 14*w (h A x)*active L A x*occupied L x

structure Setup (L : List (Box d)) (A : Fin d → Prop)
    (B : Window d → Nat := fun _ => 0) : Prop where
  five : size A = 5
  dag : Quiet L A
  guard : ∀ x, count L x = 0 → Keep L A B x = 1 →
    ∃ i, ¬A i ∧ axis x i = none ∧ serves L i x ∧ ∀ u, Keep L A B (put x i u) = 1

structure Pick (L : List (Box d)) (A : Fin d → Prop) (M : Fin d → Window d → Nat)
    (B : Window d → Nat := fun _ => 0) : Prop where
  run : Foot.Runs L (Keep L A B) M
  star : ∀ i x, M i x ≠ 0 → ¬A i ∧ axis x i = none

end Ternary.Active.Refine.Cascade
