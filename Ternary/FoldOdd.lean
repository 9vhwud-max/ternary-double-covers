import Ternary.FoldSingle

namespace Ternary.Active.Refine.Foot.Offset.Front.HubBox
open Chart Lower Corner Cascade RG SupportCode Carrier Junction
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x : Window d}
  {b c t : Box d}

variable {f : Fin 5 → Fin d} {r s : Fin 5} {y : Window d} {u : Box d}
  {a : Fin 6} {M : Fin 5 → Fin 5}
variable {v : Fin 5 → Fin 3} {e : Box d}

private theorem seedOnce (h : Peak L x b c) (w : Wheel L x b f)
    (e0 : Seed L x b c (f 0) (f 1) (f 3) e) :
    total L (fun t => flag (t=e)) = 1 ∧ ∀ i, isPair (axis e (f i)) = 1 := by
  rcases e0 with rfl|rfl|⟨j,m,g⟩
  · exact ⟨once h.pair,fun i => (h.pair.sides h.cov (step_gold (w.gold i))).1⟩
  · exact ⟨once h.pair.swap,fun i => (h.pair.sides h.cov (step_gold (w.gold i))).2.1⟩
  have hj : Gold L j x := by rcases m with rfl|rfl|rfl <;> exact w.gold _
  have mark := Free.Cross.move h.pair.2.1 j
  have nz : count L (flip b x j) ≠ 0 := by
    rw [←point_size];intro z;rw [List.length_eq_zero_iff.mp z] at mark;contradiction
  have ct : Centre L (flip b x j) e b :=
    ⟨positive h.cov ((fixed L j x _).mpr hj.1.1) nz,g.2.2.1,mark,g.1⟩
  exact ⟨once ct,fun i => (carriers h.cov h.cap h.pair h.five h.rb h.rc hj g (w.gold i)).1⟩


noncomputable def secondaries (L : List (Box d)) (x : Window d) (b c : Box d) (f : Fin 5 → Fin d) :=
  L.filter (fun t => decide (NewBox x b c t f))

theorem inSecond : t ∈ secondaries L x b c f ↔ t ∈ L ∧ NewBox x b c t f := by
  simp [secondaries]

theorem plainSpin (p : Plain5 t f) (i : Fin 5) : Plain5 t (rot f i) :=
  fun j => p (i+j)

private theorem moveNew (q : PassAt x b c t f v) (hv : Binary v)
    (n : ¬Plain5 t f) : NewBox x b c t f := by
  refine ⟨q.1.1,?_,?_⟩
  · intro i
    by_cases m : Mid i
    · have a := q.2 i m
      rcases hv i with e|e
      · rw [e] at a;exact .inl a
      rw [e] at a;exact .inr a
    have y : CrossBit x b c t (f i) := by
      unfold Mid at m
      rcases (show i=2 ∨ i=4 by omega) with rfl|rfl
      · exact q.1.2.1
      exact q.1.2.2
    exact y.imp And.left And.left
  apply Classical.byContradiction
  intro no
  apply n;intro j
  have u : isPair (axis t (f j)) ≠ 0 := fun g => no ⟨j,g⟩
  cases h : axis t (f j) <;> rw [h] at u <;> simp [isPair] at *

theorem foldSum {α : Type} (D : List α) {a b : α → Nat}
    (q : ∀ t ∈ D, a t = b t) : total D a = total D b :=
  Nat.le_antisymm (total_le D _ _ (fun t m => Nat.le_of_eq (q t m)))
    (total_le D _ _ (fun t m => Nat.le_of_eq (q t m).symm))

private theorem partSum (D : List (Box d)) (g : Box d → Nat) :
    total (secondaries D x b c f) g =
      total D (fun t => if NewBox x b c t f then g t else 0) := by
  induction D with
  | nil => rfl
  | cons t l ih =>
    unfold secondaries at *
    by_cases q : NewBox x b c t f <;> simp [q,ih]

/-- All 40 odd constraints can be imposed on this *same multiset*.
The cyclic rotation changes the queried face, not the list. -/
theorem oddFace (h : Peak L x b c) (w : Wheel L x b f)
    (no : ¬Spans L x b c (rot f r)) (hv : Binary v) :
    movers (secondaries L x b c f) x b c (rot f r) v % 2 = 1 := by
  have g := w.spin r
  obtain ⟨y,s⟩ := start g c hv
  obtain ⟨e,_,es,me,pe,_⟩ := facePair h g s
  obtain ⟨one,paired⟩ := seedOnce h g es
  have ne : ¬NewBox x b c e f := by
    rintro ⟨_,_,i,m⟩
    have q := paired (i-r)
    unfold rot at q
    rw [show r+(i-r)=i from (by decide +kernel : ∀ i j : Fin 5, j+(i-j)=i) i r] at q
    omega
  let a := fun t => flag (PassAt x b c t (rot f r) v)
  have eq : total L a =
      total L (fun t => (if NewBox x b c t f then a t else 0) + flag (t=e)) := by
    apply foldSum
    intro t mt
    by_cases u : t=e
    · subst t;simp [ne,a,pe,flag]
    by_cases z : NewBox x b c t f
    · simp [z,flag,u]
    have n : ¬ PassAt x b c t (rot f r) v := by
      intro p
      have t5 : Plain5 t (rot f r) := Classical.byContradiction fun j =>
        z (moveNew p hv j).back
      exact u (plainUnique h g no hv mt t5 p (Carrier.marked.mp me).1 paired pe)
    simp [z,a,n,flag,u]
  rw [total_plus,one,←partSum] at eq
  have a0 : total L a % 2 = 0 := evenFace h.cov g c v
  change total (secondaries L x b c f) a % 2 = 1
  omega

end Ternary.Active.Refine.Foot.Offset.Front.HubBox
