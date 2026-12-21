import Ternary.SpanSeed

namespace Ternary.Active.Refine.Foot.Offset.Front.HubBox
open Chart Lower Corner Cascade RG SupportCode Carrier Junction
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x : Window d}
  {b c t : Box d}

variable {f : Fin 5 → Fin d} {r s : Fin 5} {y : Window d} {u : Box d}
  {a : Fin 6} {M : Fin 5 → Fin 5}
variable {v : Fin 5 → Fin 3} {e : Box d}

/-- A box visible at the far shell with at least one singleton on the
five axes. Such a box is neither an initial carrier nor a shared thin box. -/
def NewBox (x : Window d) (b c t : Box d) (f : Fin 5 → Fin d) :=
  Remote x t f ∧ (∀ i, Ink x b c t (f i) 1 ∨ Ink x b c t (f i) 2) ∧
    ∃ i, isPair (axis t (f i)) = 0

theorem NewBox.back (p : NewBox x b c t (rot f r)) : NewBox x b c t f := by
  refine ⟨fun i no => p.1 i (fun j => no _),?_,?_⟩
  · intro i
    have q := p.2.1 (i-r)
    unfold rot at q
    rwa [show r+(i-r)=i from (by decide +kernel : ∀ a b : Fin 5, a+(b-a)=b) _ _] at q
  obtain ⟨i,m⟩ := p.2.2
  exact ⟨r+i,m⟩

theorem offThin (h : Peak L x b c) (w : Wheel L x b f)
    (a : NewBox x b c t f) (m : Skip x u (f 0) (f 1) (f 3))
    (z : ∃ i : Fin 5, (i=2 ∨ i=4) ∧ isPair (axis u (f i)) = 0) : t ≠ u := by
  rintro rfl
  obtain ⟨i,hi,side⟩ := z
  have k := a.2.1 i
  have n := (exactKey w m).off i (by unfold Mid;omega)
  have q : CrossBit x b c t (f i) := by
    have s := mt (switch_test h (w.gold i) t).1.mp n
    unfold CrossBit;grind
  rcases (switch_test h (w.gold i) t).2.1.mp q with q|q
  · have := q.2;omega
  have := (m _).mp q.1
  rcases this with e|e|e <;> have := w.inj _ _ e <;> omega

def Shaded (L : List (Box d)) (x : Window d) (b c : Box d) (f : Fin 5 → Fin d) :=
  ∀ v, Binary v → ∃ t ∈ L, NewBox x b c t f ∧ PassAt x b c t f v

def Clear3 (L : List (Box d)) (x : Window d) (b c : Box d) (f : Fin 5 → Fin d) :=
  ∀ y, Vertex x b c (f 0) (f 1) (f 3) y → count L y ≤ 2

theorem shaded (h : Peak L x b c) (w : Wheel L x b f) (light : Clear3 L x b c f)
    (supply : ∀ v, Binary v → ∀ y, Start x b c f v y →
      ∃ t ∈ atPoint L y, Skip x t (f 0) (f 1) (f 3) ∧
        ∃ i, isPair (axis t (f i)) = 0) : Shaded L x b c f := by
  intro v hv
  obtain ⟨y,s⟩ := start w c hv
  obtain ⟨e,t,es,me,_,mt,n,p⟩ := facePair h w s
  obtain ⟨u,mu,cut,thin⟩ := supply v hv y s
  have old := fresh h.pair (w.sep (by decide : (0:Fin 5) ≠ 1)) cut
  have ue : u ≠ e := by
    rcases es with rfl|rfl|⟨i,_,a⟩
    · exact old.1
    · exact old.2.1
    exact old.2.2 i e a
  refine ⟨t,mt,⟨p.1.1,?_,?_⟩,p⟩
  · intro i
    by_cases q : Mid i
    · have z := p.2 _ q
      rcases hv i with k|k
      · rw [k] at z;exact .inl z
      rw [k] at z;exact .inr z
    have r : CrossBit x b c t (f i) := by
      unfold Mid at q;rcases (show i=2 ∨ i=4 by omega) with rfl|rfl
      · exact p.1.2.1
      exact p.1.2.2
    exact r.imp And.left And.left
  apply Classical.byContradiction;intro no
  have ext (i) (hi : i=2 ∨ i=4) : edge (axis t (f i)) (axis x (f i)) = 1 := by
    have q : CrossBit x b c t (f i) := by
      rcases hi with rfl|rfl
      · exact p.1.2.1
      exact p.1.2.2
    rcases (switch_test h (w.gold i) _).2.1.mp q with q|q
    · exact q.1
    exact (no ⟨i,q.2⟩).elim
  have ne : t ≠ u := by rintro rfl;exact no thin
  have := triple4 h.cov (s.backAt w mt p ext) mu me ne n ue
  have := light y s.1;omega

theorem shadeThin (h : Peak L x b c) (w : Wheel L x b f) (light : Clear3 L x b c f)
    (g : ThinWing L x b c f) : Shaded L x b c f := by
  obtain ⟨t,i,_,si,cut,cube,_⟩ := g
  apply shaded h w light
  rintro v hv y ⟨⟨r,s,u,m,n,l,rfl⟩,_⟩
  exact ⟨t,cube r s u m n l,cut,i,si⟩

end Ternary.Active.Refine.Foot.Offset.Front.HubBox
