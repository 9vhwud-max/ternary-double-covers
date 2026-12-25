import Ternary.ShrikeLift

/-! A single ticket per empty parent, retaining unbooked triangles in the flag calculation. -/
namespace Ternary.Shrike
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)} {b : Box d} {c : Window d}
def oddStar (L : List (Box d)) (c : Window d) (i : Fin d) : Prop :=
  axis c i = none ∧ (edges L c i).length % 2 = 1

/-- Nominate just one live line at each empty window. We only restrict the
triangle tariff; the cube test still uses every good direction. -/
noncomputable def ticket (L : List (Box d)) (c : Window d) (i : Fin d) : Nat := by
  classical
  exact if h : ∃ j, oddStar L c j then if i = h.choose then 1 else 0 else 0

theorem ticket_mass (L : List (Box d)) (c : Window d) : sumI (ticket L c) ≤ 1 := by
  classical
  by_cases h : ∃ j, oddStar L c j
  · have e : ticket L c = fun i => if i = h.choose then 1 else 0 := by
      funext i; simp [ticket,h]
    rw [e,sumI_delta]; omega
  · have e : ticket L c = fun _ => 0 := by funext i; simp [ticket,h]
    rw [e,sumI_zero]; omega

theorem ticket_bit (L : List (Box d)) (c : Window d) (i : Fin d) : ticket L c i ≤ 1 :=
  Nat.le_trans (sumI_ge _ i) (ticket_mass L c)

theorem assigned (h : Double L) (c : Window d) (hz : units L c = []) :
    ∃ i, axis c i = none ∧ (edges L c i).length % 2 = 1 ∧ ticket L c i = 1 := by
  classical
  have he : ∃ j, oddStar L c j := odd_dir h c hz
  exact ⟨he.choose,he.choose_spec.1,he.choose_spec.2,by simp [ticket,he]⟩

noncomputable def used (L : List (Box d)) (c : Window d) (i : Fin d) :=
  good L c i * ticket L (put c i none) i

noncomputable def lost (L : List (Box d)) (c : Window d) (i : Fin d) :=
  good L c i - used L c i

noncomputable def paid (L : List (Box d)) (c : Window d) := sumI (used L c)
noncomputable def free (L : List (Box d)) (c : Window d) := sumI (lost L c)

theorem used_le (L : List (Box d)) (c : Window d) (i : Fin d) : used L c i ≤ good L c i := by
  unfold used
  have := Nat.mul_le_mul_left (good L c i) (ticket_bit L (put c i none) i)
  omega

theorem split_fee (L : List (Box d)) (c : Window d) (i : Fin d) :
    used L c i + lost L c i = good L c i := by
  unfold lost; exact Nat.add_sub_of_le (used_le L c i)

theorem split_total (L : List (Box d)) (c : Window d) :
    paid L c + free L c = goodN L c := by
  rw [paid, free, goodN, ←sumI_add]
  exact congrArg sumI (funext (split_fee L c))

theorem used_child (L : List (Box d)) (c : Window d) (i : Fin d)
    (hi : axis c i = none) (hv : ticket L c i = 1) (v : Fin 3) :
    used L (child c i v) i = good L (child c i v) i := by
  rw [used,undo_child c i v hi,hv,Nat.mul_one]

end Ternary.Shrike
