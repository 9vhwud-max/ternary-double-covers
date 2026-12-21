import Ternary.RingGrid

namespace Ternary.Active.Refine.Foot.Offset.Front.HubBox
open Chart Lower Corner Cascade RG SupportCode Carrier Junction
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x : Window d}
  {b c t : Box d}

variable {f : Fin 5 → Fin d} {r s : Fin 5} {y : Window d}

/-- Shared completion, wide on both axes outside the cycle. -/
def Wing (L : List (Box d)) (x : Window d) (b c : Box d) (f : Fin 5 → Fin d) (t : Box d) :=
  t ∈ L ∧ Skip x t (f 0) (f 1) (f 3) ∧ Cube L x b c t (f 0) (f 1) (f 3) ∧
  ∀ i, isPair (axis t (f i)) = 1

def WideAt (L : List (Box d)) (x : Window d) (b c : Box d) (f : Fin 5 → Fin d) :=
  ∃ t, Wing L x b c f t

def Leak (L : List (Box d)) (x : Window d) (b c : Box d) (f : Fin 5 → Fin d) :=
  (∃ t, Wing L x b c f t ∧ Ink x b c t (f 2) 2) ∨
  (∃ t, Wing L x b c (rot f 2) t ∧ Ink x b c t (f 1) 1)

def Clean (L : List (Box d)) (x : Window d) (b c : Box d) (f : Fin 5 → Fin d) :=
  ∃ t, Wing L x b c f t ∧ Ink x b c t (f 2) 1 ∧ Ink x b c t (f 4) 2

private theorem choiceAt (s t r : Side) (u : Cut) (p : isPair s = 1) (q : isPair t = 1)
    (ne : s ≠ t) (a : edge s u = 1) (z : edge t u = 1) (m : isPair r = 1) :
    (edge r u = 0 → edge r (switch s u) = 1 ∧ edge r (switch t u) = 1) ∧
    (edge r (switch s u) = 1 ∨ edge r (switch t u) = 1) := by
  cases s <;> cases t <;> cases r <;> try contradiction
  cases u <;> decide +revert +kernel

theorem Wing.choice (h : Peak L x b c) (w : Wheel L x b f)
    (a : Wing L x b c f t) (r : Fin 5) :
    (edge (axis t (f r)) (axis x (f r)) = 0 →
      Ink x b c t (f r) 1 ∧ Ink x b c t (f r) 2) ∧
    (Ink x b c t (f r) 1 ∨ Ink x b c t (f r) 2) := by
  obtain ⟨p,q,n⟩ := h.pair.sides h.cov (step_gold (w.gold r))
  exact choiceAt _ _ _ _ p q n (at_side h.pair.2.1 _) (at_side h.pair.2.2.1 _) (a.2.2.2 r)

theorem Wing.bits (h : Peak L x b c) (w : Wheel L x b f)
    (a : Wing L x b c f t) (i : Fin 5) (k : i=0 ∨ i=1 ∨ i=3) :
    Ink x b c t (f i) 1 ∧ Ink x b c t (f i) 2 := by
  apply (a.choice h w i).1
  apply (a.2.1 _).mpr
  rcases k with rfl|rfl|rfl <;> simp

theorem Wing.out (a : Wing L x b c f t) (i : Fin d)
    (k : i ≠ f 0 ∧ i ≠ f 1 ∧ i ≠ f 3) : edge (axis t i) (axis x i) = 1 := by
  have e : edge (axis t i) (axis x i) ≠ 0 := fun z => by
    have := (a.2.1 i).mp z;grind
  unfold edge at *;omega

theorem Wing.old (h : Peak L x b c) (w : Wheel L x b f) (a : Wing L x b c f t)
    (i : Fin d) (e : Box d) (u : Third L x b c i e) : t ≠ e :=
  (fresh h.pair (w.sep (by decide : (0:Fin 5) ≠ 1)) a.2.1).2.2 i e u

theorem Wheel.clean (h : Peak L x b c) (w : Wheel L x b f)
    (wide : WideAt L x b c f) (m : ¬Leak L x b c f) (n : ¬Leak L x b c (rot f 3)) :
    Clean L x b c f := by
  obtain ⟨t,a⟩ := wide
  refine ⟨t,a,(a.choice h w 2).2.resolve_right (fun z => m (.inl ⟨t,a,z⟩)),
    (a.choice h w 4).2.resolve_left ?_⟩
  intro z
  have eq : rot (rot f 3) 2 = f := by
    rw [rot_rot]; funext i
    exact congrArg f ((by decide +kernel : ∀ i : Fin 5, (3+2)+i=i) i)
  exact n (.inr ⟨t,by rw [eq];exact a,z⟩)

def stripe (v : Fin 3) : Fin 5 → Fin 3 := row5 1 1 2 2 v

def TraceAt (x : Window d) (b c : Box d) (f : Fin 5 → Fin d)
    (v : Fin 3) (y : Window d) := Plot x b c f (stripe v) y

theorem imprint {v : Fin 3} (p : TraceAt x b c f v y) (a : Wing L x b c (rot f r) t)
    (a0 : Ink x b c t (f 0) 1) (a1 : Ink x b c t (f 1) 1)
    (a2 : Ink x b c t (f 2) 2) (a3 : Ink x b c t (f 3) 2)
    (a4 : Ink x b c t (f 4) v) : t ∈ atPoint L y := by
  apply Plot.hit p a.1 (fun i no => a.out i ⟨no _,no _,no _⟩)
  intro i;rcases fiveCases i with rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a1
  · exact a2
  · exact a3
  · exact a4

theorem rotZero (f : Fin 5 → Fin d) : rot f 0 = f := by
  funext i;exact congrArg f ((by decide +kernel : ∀ i : Fin 5, 0+i=i) i)

theorem Wing.diff {u : Box d} (w : Wheel L x b f)
    (a : Wing L x b c (rot f r) t) (z : Wing L x b c (rot f s) u) (rs : r ≠ s) : t ≠ u := by
  rintro rfl
  have eq (i : Fin 5) : (i=r+0 ∨ i=r+1 ∨ i=r+3) ↔ (i=s+0 ∨ i=s+1 ∨ i=s+3) := by
    have m (i j) : f i=f j ↔ i=j := ⟨w.inj i j,congrArg f⟩
    simpa only [rot,m] using (a.2.1 (f i)).symm.trans (z.2.1 (f i))
  have tab : ∀ a b : Fin 5, ((a=a+0 ∨ a=a+1 ∨ a=a+3) ↔ (a=b+0 ∨ a=b+1 ∨ a=b+3)) →
      ((b=a+0 ∨ b=a+1 ∨ b=a+3) ↔ (b=b+0 ∨ b=b+1 ∨ b=b+3)) → a=b := by decide +kernel
  exact rs (tab _ _ (eq r) (eq s))

end Ternary.Active.Refine.Foot.Offset.Front.HubBox
