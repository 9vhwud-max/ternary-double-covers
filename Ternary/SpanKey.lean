import Ternary.RingEnd

namespace Ternary.Active.Refine.Foot.Offset.Front.HubBox
open Chart Lower Corner Cascade RG SupportCode Carrier Junction
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x : Window d}
  {b c t : Box d}

variable {f : Fin 5 → Fin d} {r s : Fin 5} {y : Window d} {u : Box d}
  {a : Fin 6} {M : Fin 5 → Fin 5}

/-- On the three inner axes we require rejection of the old letter.
The two outer axes may use stars. Uniqueness of the label comes from
either the rejected axes or the pair-rejected axes. -/
def Mid (i : Fin 5) := i=0 ∨ i=1 ∨ i=3

def Deny (x : Window d) (t : Box d) (i : Fin d) := edge (axis t i) (axis x i) = 0

def Both (x : Window d) (t : Box d) (i : Fin d) := Deny x t i ∧ isPair (axis t i) = 1

structure Key (x : Window d) (t : Box d) (f : Fin 5 → Fin d) : Prop where
  on3 : ∀ i, Mid i → Deny x t (f i)
  off : ∀ i, ¬Mid i → ¬Both x t (f i)
  mode : (∀ i, ¬Mid i → ¬Deny x t (f i)) ∨ (∀ i, Mid i → Both x t (f i))

theorem exactKey (w : Wheel L x b f) (e : Skip x t (f 0) (f 1) (f 3)) : Key x t f := by
  have eq (i) : Deny x t (f i) ↔ Mid i := by
    have m (i j) : f i=f j ↔ i=j := ⟨w.inj i j,congrArg f⟩
    simpa only [Deny,m,Mid] using e (f i)
  exact ⟨fun i => (eq i).mpr,fun i n k => n ((eq i).mp k.1),
    .inl (fun i n k => n ((eq i).mp k))⟩

private theorem separate (r s : Fin 5) (ne : r ≠ s) :
    ∃ i j : Fin 5, r+i=s+j ∧ Mid i ∧ ¬Mid j := by
  have h : ∀ r s : Fin 5, r ≠ s →
      ∃ i j : Fin 5, r+i=s+j ∧ (i=0 ∨ i=1 ∨ i=3) ∧ (j=2 ∨ j=4) := by decide +kernel
  obtain ⟨i,j,e,a,q⟩ := h _ _ ne
  exact ⟨i,j,e,a,by unfold Mid;omega⟩

private theorem pairMode (a : Key x t (rot f r)) (z : Key x t (rot f s))
    (ne : r ≠ s) : ∀ i, Mid i → Both x t (rot f r i) := by
  apply a.mode.resolve_left
  intro m
  obtain ⟨i,j,e,g,k⟩ := separate s r ne.symm
  have p := z.on3 _ g
  unfold rot at m p;rw [e] at p;exact m _ k p

theorem Key.diff (a : Key x t (rot f r)) (z : Key x u (rot f s)) (ne : r ≠ s) : t ≠ u := by
  rintro rfl
  obtain ⟨i,j,e,g,k⟩ := separate r s ne
  have p := pairMode a z ne i g
  apply z.off j k;unfold rot at p ⊢;rwa [e] at p

theorem Key.notB (a : Key x t f) (p : Centre L x b c) : t ≠ b := by
  rintro rfl
  have l := a.on3 0 (.inl rfl)
  unfold Deny at l;rw [at_side p.2.1] at l;contradiction

theorem Key.old (a : Key x t f) (w : Wheel L x b f)
    (m : Third L x b c i u) : t ≠ u := by
  rintro rfl
  have eq (j) (k : Mid j) : i=f j := by
    apply Classical.byContradiction; intro no
    have y := at_side m.2.2.1 (f j)
    unfold Chart.flip at y;rw [axis_put_other _ _ _ _ no] at y
    have := a.on3 j k;unfold Deny at this;omega
  exact w.sep (by decide : (0:Fin 5) ≠ 1)
    ((eq 0 (.inl rfl)).symm.trans (eq 1 (.inr (.inl rfl))))

def Binary (v : Fin 5 → Fin 3) := ∀ i, v i=1 ∨ v i=2

def Remote (x : Window d) (t : Box d) (f : Fin 5 → Fin d) :=
  ∀ i, (∀ r, i ≠ f r) → edge (axis t i) (axis x i) = 1

/-- One exterior code, but a different physical box may serve each corner. -/
def Panel (L : List (Box d)) (x : Window d) (b c : Box d) (f : Fin 5 → Fin d) (k : Fin 5) :=
  k ≠ 4 ∧ ∀ v, Binary v → hitCode (v 2) (v 4) = k →
    ∃ t ∈ L, Key x t f ∧ Remote x t f ∧ ∀ i, Ink x b c t (f i) (v i)

def Spans (L : List (Box d)) (x : Window d) (b c : Box d) (f : Fin 5 → Fin d) :=
  ∃ k, Panel L x b c f k

theorem WideAt.span (h : Peak L x b c) (w : Wheel L x b f) (q : WideAt L x b c f) :
    Spans L x b c f := by
  obtain ⟨k,n,t,a,l⟩ := encode5 h w q
  refine ⟨k,n,?_⟩
  intro v vp e
  refine ⟨t,a.1,exactKey w a.2.1,fun i no => a.out _ ⟨no _,no _,no _⟩,?_⟩
  have p := l _ _ (vp 2) (vp 4) e.symm
  intro i
  by_cases m : Mid i
  · have j := a.bits h w i m
    rcases vp i with s|s <;> rw [s] <;> first | exact j.1 | exact j.2
  unfold Mid at m
  rcases (show i=2 ∨ i=4 by omega) with rfl|rfl
  · exact p.1
  exact p.2

theorem panelHit (p : Plot x b c f (digits a) y)
    (m : Panel L x b c (rot f r) (desired a r)) :
    ∃ t, Key x t (rot f r) ∧ t ∈ atPoint L y := by
  obtain ⟨t,mt,k,u,z⟩ := m.2 (fun i => digits a (r+i)) (fun _ => digitNZ _ _) rfl
  refine ⟨t,k,p.hit mt (fun i no => u _ (fun j => no (r+j))) ?_⟩
  intro i
  have h := z (i-r)
  unfold rot at h
  rw [show r+(i-r)=i from (by decide +kernel : ∀ r i : Fin 5, r+(i-r)=i) r i] at h
  exact h

end Ternary.Active.Refine.Foot.Offset.Front.HubBox
