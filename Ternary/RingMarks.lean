import Ternary.RingWing

namespace Ternary.Active.Refine.Foot.Offset.Front.HubBox
open Chart Lower Corner Cascade RG SupportCode Carrier Junction
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x : Window d}
  {b c t : Box d}

variable {f : Fin 5 → Fin d} {r s : Fin 5} {y : Window d}
variable {Y : Fin 3 → Window d} {u v : Box d} {a : Fin 3}

private theorem own (a : t ∈ atPoint L (flip b x i)) :
    edge (axis t i) (switch (axis b i) (axis x i)) = 1 := by
  have := at_side a i;unfold Chart.flip at this;rw [axis_put_self] at this;exact this

private theorem forward (h : Peak L x b c) (w : Wheel L x b f)
    (m : Third L x b c (f r) t) (rs : r ≠ s) (e : serves L (f s) (flip b x (f r))) :
    Ink x b c t (f s) 2 := by
  have q := forced h.cov h.pair (w.gold r).1.1 (step_gold (w.gold s)) m (w.sep rs) (h.rb _ (w.gold r) _ e)
  unfold Ink;rw [q];exact own (Free.Cross.move h.pair.2.2.1 _)

private theorem backward (h : Peak L x b c) (w : Wheel L x b f)
    (m : Third L x b c (f r) t) (rs : r ≠ s) (e : serves L (f r) (flip b x (f s))) :
    Ink x b c t (f s) 1 := by
  have o := opposed h.cov h.cap h.pair h.five h.rb h.rc h.qb h.qc (w.gold s) (w.gold r) (w.sep rs.symm) e
  have q := ((carriers h.cov h.cap h.pair h.five h.rb h.rc (w.gold r) m (w.gold s)).2
      (w.sep rs.symm)).2.mpr o
  unfold Ink;rw [q];exact own (Free.Cross.move h.pair.2.1 _)

private theorem unchanged (m : Third L x b c i t) (a : i ≠ j) : edge (axis t j) (axis x j) = 1 := by
  have := at_side m.2.2.1 j
  unfold Chart.flip at this;rw [axis_put_other _ _ _ _ a] at this;exact this

def Bar (x : Window d) (b c : Box d) (f : Fin 5 → Fin d) (Y : Fin 3 → Window d) :=
  ∀ v, TraceAt x b c f v (Y v)

theorem Bar.seeds (h : Peak L x b c) (w : Wheel L x b f) (p : Bar x b c f Y) :
    (∃ t, Third L x b c (f 1) t ∧ t ∈ atPoint L (Y 0) ∧ t ∈ atPoint L (Y 1)) ∧
    (∃ t, Third L x b c (f 2) t ∧ t ∈ atPoint L (Y 0) ∧ t ∈ atPoint L (Y 2)) := by
  constructor
  · obtain ⟨t,m⟩ := completion h.cov h.pair (step_gold (w.gold 1))
    refine ⟨t,m,?_⟩
    have a0 := backward (s:=0) h w m (by decide) (w.arc 0).1
    have a1 : Ink x b c t (f 1) 1 := own m.2.2.1
    have a2 := forward (s:=2) h w m (by decide) (w.arc 1).1
    have a3 := forward (s:=3) h w m (by decide) (w.arc 1).2
    have a4 := backward (s:=4) h w m (by decide) (w.arc 4).2
    have a5 : Ink x b c t (f 4) 0 := unchanged m (w.sep (by decide))
    constructor
    all_goals
      apply Plot.hit (p _) (Carrier.marked.mp m.2.2.1).1 (fun i no => unchanged m (no _).symm)
      intro r; rcases fiveCases r with rfl|rfl|rfl|rfl|rfl <;>
        first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5
  · obtain ⟨t,m⟩ := completion h.cov h.pair (step_gold (w.gold 2))
    refine ⟨t,m,?_⟩
    have a0 := backward (s:=0) h w m (by decide) (w.arc 0).2
    have a1 := backward (s:=1) h w m (by decide) (w.arc 1).1
    have a2 : Ink x b c t (f 2) 2 := own m.2.2.2
    have a3 := forward (s:=3) h w m (by decide) (w.arc 2).1
    have a4 := forward (s:=4) h w m (by decide) (w.arc 2).2
    have a5 : Ink x b c t (f 4) 0 := unchanged m (w.sep (by decide))
    constructor
    all_goals
      apply Plot.hit (p _) (Carrier.marked.mp m.2.2.1).1 (fun i no => unchanged m (no _).symm)
      intro r; rcases fiveCases r with rfl|rfl|rfl|rfl|rfl <;>
        first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5

theorem Bar.leak (h : Peak L x b c) (w : Wheel L x b f) (p : Bar x b c f Y)
    (e : Leak L x b c f) :
    ∃ i t, (i=0 ∨ i=2) ∧ Wing L x b c (rot f i) t ∧ t ∈ atPoint L (Y 0) ∧
      (t ∈ atPoint L (Y 1) ∨ t ∈ atPoint L (Y 2)) := by
  rcases e with ⟨t,m,z⟩|⟨t,m,z⟩
  · have q : Wing L x b c (rot f 0) t := by rw [rotZero];exact m
    have a (r) := imprint (p r) q (m.bits h w 0 (by decide)).1 (m.bits h w 1 (by decide)).1
      z (m.bits h w 3 (by decide)).2
    refine ⟨0,t,.inl rfl,q,a 0 (m.out _ ⟨w.sep (by decide),w.sep (by decide),w.sep (by decide)⟩),?_⟩
    exact (m.choice h w 4).2.imp (a 1) (a 2)
  · have k := w.spin 2
    have a (r) := imprint (p r) m (m.bits h k 3 (by decide)).1 z (m.bits h k 0 (by decide)).2
      (m.bits h k 1 (by decide)).2
    have z0 : Ink x b c t (f 4) 0 :=
      m.out _ ⟨w.sep (by decide : (4:Fin 5) ≠ 2), w.sep (by decide : (4:Fin 5) ≠ 3),
        w.sep (by decide : (4:Fin 5) ≠ 0)⟩
    exact ⟨2,t,.inr rfl,m,a 0 z0,(m.choice h k 2).2.imp (a 1) (a 2)⟩

def Along (L : List (Box d)) (x : Window d) (b c : Box d) (f : Fin 5 → Fin d)
    (Y : Fin 3 → Window d) (r : Fin 5) :=
  ∃ t, Wing L x b c (rot f r) t ∧ t ∈ atPoint L (Y 1) ∧ t ∈ atPoint L (Y 2)

theorem Bar.clean (h : Peak L x b c) (w : Wheel L x b f) (p : Bar x b c f Y)
    (rs : r=3 ∨ r=4) (e : Clean L x b c (rot f r)) : Along L x b c f Y r := by
  obtain ⟨t,m,a,z⟩ := e
  have k := w.spin r
  have u := m.bits h k 0 (by decide)
  have v := m.bits h k 1 (by decide)
  have q := m.bits h k 3 (by decide)
  refine ⟨t,m,?_⟩
  rcases rs with rfl|rfl
  · have j (r) := imprint (p r) m a q.1 z u.2
    exact ⟨j 1 v.1,j 2 v.2⟩
  · have j (r) := imprint (p r) m v.1 a q.2 z
    exact ⟨j 1 u.1,j 2 u.2⟩

end Ternary.Active.Refine.Foot.Offset.Front.HubBox
