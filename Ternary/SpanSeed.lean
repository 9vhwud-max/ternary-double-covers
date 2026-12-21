import Ternary.SpanParity

namespace Ternary.Active.Refine.Foot.Offset.Front.HubBox
open Chart Lower Corner Cascade RG SupportCode Carrier Junction
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x : Window d}
  {b c t : Box d}

variable {f : Fin 5 → Fin d} {r s : Fin 5} {y : Window d} {u : Box d}
  {a : Fin 6} {M : Fin 5 → Fin 5}
variable {v : Fin 5 → Fin 3} {e : Box d}

/-- The face selects the three changed coordinates and leaves the
other coordinates at the original symbol. -/
def Start (x : Window d) (b c : Box d) (f : Fin 5 → Fin d) (v : Fin 5 → Fin 3)
    (y : Window d) :=
  Vertex x b c (f 0) (f 1) (f 3) y ∧
    (∀ i, Mid i → axis y (f i) = letter x b c (f i) (v i)) ∧
    (∀ i, i ≠ f 0 → i ≠ f 1 → i ≠ f 3 → axis y i = axis x i)

theorem start (w : Wheel L x b f) (c : Box d) (hv : Binary v) :
    ∃ y, Start x b c f v y := by
  let z (r) := if v r=1 then b else c
  have pick (r) : z r=b ∨ z r=c := by unfold z;split <;> simp
  have valAt (r) : switch (axis (z r) (f r)) (axis x (f r)) = letter x b c (f r) (v r) := by
    unfold z;rcases hv r with l|l <;> rw [l] <;> rfl
  have i := w.sep (by decide : (0:Fin 5) ≠ 1)
  have j := w.sep (by decide : (1:Fin 5) ≠ 3)
  have k := w.sep (by decide : (3:Fin 5) ≠ 0)
  refine ⟨_,⟨z 0,z 1,z 3,pick _,pick _,pick _,rfl⟩,?_,?_⟩
  · intro r m
    unfold Chart.flip
    rcases m with rfl|rfl|rfl
    · rw [axis_put_other _ _ _ _ k,axis_put_other _ _ _ _ i.symm,axis_put_self,valAt]
    · rw [axis_put_other _ _ _ _ j.symm,axis_put_self,axis_put_other _ _ _ _ i,valAt]
    rw [axis_put_self,axis_put_other _ _ _ _ j,axis_put_other _ _ _ _ k.symm,valAt]
  intro r a u l; unfold Chart.flip
  rw [axis_put_other _ _ _ _ l.symm,axis_put_other _ _ _ _ u.symm,axis_put_other _ _ _ _ a.symm]

theorem Start.ext (s : Start x b c f v y) (w : Wheel L x b f) (r) (p : r=2 ∨ r=4) :
    axis y (f r) = axis x (f r) :=
  s.2.2 _ (w.sep (by omega)) (w.sep (by omega)) (w.sep (by omega))

theorem Start.ink (s : Start x b c f v y) (m : t ∈ atPoint L y) (r) (mr : Mid r) :
    Ink x b c t (f r) (v r) := by
  have z := at_side m (f r);rwa [s.2.1 r mr] at z

theorem Start.remote (s : Start x b c f v y) (m : t ∈ atPoint L y) : Remote x t f := by
  intro i no
  have z := at_side m i;rw [s.2.2 _ (no _) (no _) (no _)] at z;exact z

theorem Start.backAt (s : Start x b c f v y) (w : Wheel L x b f) (mt : t ∈ L)
    (p : PassAt x b c t f v)
    (old : ∀ i : Fin 5, i=2 ∨ i=4 → edge (axis t (f i)) (axis x (f i)) = 1) :
    t ∈ atPoint L y := by
  let u := flank v 0 0
  have q : Plot x b c f u y := by
    refine ⟨?_,fun i n => s.2.2 _ (n _) (n _) (n _)⟩
    intro i
    by_cases m : Mid i
    · rw [s.2.1 i m]
      unfold Mid at m; simp [u,flank,show i≠2 by omega,show i≠4 by omega]
    unfold Mid at m
    rcases (show i=2 ∨ i=4 by omega) with rfl|rfl
    · exact s.ext w _ (.inl rfl)
    exact s.ext w _ (.inr rfl)
  apply q.hit mt p.1.1
  intro i;rcases fiveCases i with rfl|rfl|rfl|rfl|rfl
  · exact p.2 0 (by unfold Mid;decide)
  · exact p.2 1 (by unfold Mid;decide)
  · exact old _ (.inl rfl)
  · exact p.2 3 (by unfold Mid;decide)
  exact old _ (.inr rfl)

private theorem uniqueSeed (h : Peak L x b c) (w : Wheel L x b f)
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

theorem facePair (h : Peak L x b c) (w : Wheel L x b f) (s : Start x b c f v y) :
    ∃ e t, Seed L x b c (f 0) (f 1) (f 3) e ∧ e ∈ atPoint L y ∧
      PassAt x b c e f v ∧ t ∈ L ∧ t ≠ e ∧ PassAt x b c t f v := by
  obtain ⟨e,es,me⟩ := ringSeed h.cov h.cap h.pair h.five h.rb h.rc h.qb h.qc
    (w.gold 0) (w.gold 1) (w.gold 3) (w.sep (by decide)) (w.sep (by decide))
    (w.sep (by decide)) (w.arc 0).1 (w.arc 1).2 (w.arc 3).2 s.1
  obtain ⟨one,pair⟩ := uniqueSeed h w es
  have k (r) (p : r=2 ∨ r=4) : CrossBit x b c e (f r) := by
    apply (switch_test h (w.gold r) e).2.1.mpr
    exact .inl ⟨by rw [←s.ext w r p];exact at_side me _,pair r⟩
  have q : PassAt x b c e f v := ⟨⟨s.remote me,k _ (.inl rfl),k _ (.inr rfl)⟩,s.ink me⟩
  obtain ⟨t,m,d,a⟩ := nextPass h.cov w q one
  exact ⟨e,t,es,me,q,m,d,a⟩

end Ternary.Active.Refine.Foot.Offset.Front.HubBox
