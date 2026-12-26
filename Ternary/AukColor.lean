import Ternary.AukBridge

/-! Two colours defined from the ambient counts. -/
namespace Ternary.Auk
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
open Heron Pine


variable {i j k : Fin d} {x y z : Ink}

def Gap (L : List (Box d)) (v : Window d) (i k : Fin d) (a : Ink) :=
  some a ≠ axis v k ∧ ∃ t : Ink, countAt L (child (child v k a) i t)=0

open scoped Classical

noncomputable def paint (L : List (Box d)) (v : Window d) (i k : Fin d) : Ink :=
  if e : ∃ a, Gap L v i k a then e.choose else 0

def tint (s : Cut) (a : Ink) : Bool :=
  if s=some 0 then decide (a=1) else decide (a=0)

/-- The colour is intrinsic to two axes; it does not depend on the third. -/
noncomputable def colour (L : List (Box d)) (v : Window d) (i k : Fin d) :=
  tint (axis v k) (paint L v i k)

theorem tint_unique (z a b : Ink) : some a≠some z → some b≠some z →
    tint (some z) a=tint (some z) b → a=b := by
  revert z a b; decide

theorem coloured (hk : axis c k=some z)
    (hi : ∃ a, Gap L c i k a) (hj : ∃ b, Gap L c j k b)
    (e : colour L c i k=colour L c j k) :
    ∃ a, Gap L c i k a ∧ Gap L c j k a := by
  have hp : Gap L c i k (paint L c i k) := by rw [paint,dite_eq_left hi]; exact hi.choose_spec
  have hq : Gap L c j k (paint L c j k) := by rw [paint,dite_eq_left hj]; exact hj.choose_spec
  have hx := hp.1
  have hy := hq.1
  unfold colour at e
  rw [hk] at hx hy e
  rw [tint_unique z _ _ hx hy e] at hp
  exact ⟨_,hp,hq⟩

theorem letter {i : Fin d} (hi : live L c i=1) :
    ∃ a, axis c i=some a := by
  obtain ⟨p,a,_,_,_,rfl⟩ := parent hi
  exact ⟨a,child_axis _ _ _⟩

theorem whole (h : Double L) (hi : live L c i=1) (a : Ink) :
    2≤countAt L (child c i a) := by
  obtain ⟨p,t,hs,hz,ho,rfl⟩ := parent hi
  rw [child,child,put_twice]
  apply endpoint_nonzero h (i:=i)
  change live L (child p i a) i=1
  simp [live_child L p i hs,hz,ho]

end Ternary.Auk
