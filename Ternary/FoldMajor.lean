import Ternary.SpanEnd

namespace Ternary.Active.Refine.Foot.Offset.Front.HubBox
open Chart Lower Corner Cascade RG SupportCode Carrier Junction
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x : Window d}
  {b c t : Box d}

variable {f : Fin 5 → Fin d} {r s : Fin 5} {y : Window d} {u : Box d}
  {a : Fin 6} {M : Fin 5 → Fin 5}
variable {v : Fin 5 → Fin 3} {e : Box d}

/-- A transmitter that is paired on all five axes, viewed from a
majority pair of the corner. -/
structure Major (L : List (Box d)) (x : Window d) (t b l : Box d) (i j k : Fin d) : Prop where
  mem : t ∈ L
  off : ∀ a, a ≠ i → a ≠ j → a ≠ k → edge (axis t a) (axis x a) = 1
  first : edge (axis t i) (switch (axis b i) (axis x i)) = 1
  second : edge (axis t j) (switch (axis b j) (axis x j)) = 1
  last : edge (axis t k) (switch (axis l k) (axis x k)) = 1
  pair : isPair (axis t k) = 1
  fixed : ¬ (Deny x t i ∧ Deny x t j ∧ Deny x t k)

private theorem liftMark {z : Window d} (a : ∀ i, edge (axis t i) (axis z i) = 1) :
    oddHit z t = 1 := by
  induction d with
  | zero => rfl
  | succ n ih =>
    have f : overlap z.1 t.1 % 2 = 1 := a 0
    have g : vol z.2 t.2 % 2 = 1 := ih (fun j => a j.succ)
    rw [oddHit,vol,Nat.mul_mod,f,g]

private theorem Major.back {l : Box d} (a : Major L x t b l i j k)
    (h : Peak L x b c) (gi : Gold L i x) (gj : Gold L j x) (gk : Gold L k x)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (p : serves L j (flip b x i)) (q : serves L k (flip b x j)) (r : serves L i (flip b x k)) :
    t ∈ atPoint L (flip b (flip b x i) j) := by
  have dk : edge (axis t k) (axis x k) = 1 := by
    apply Classical.byContradiction;intro nn
    have d0 : Deny x t k := by unfold Deny edge at *;omega
    have ink : edge (axis t k) (switch (axis b k) (axis x k)) = 1 :=
      (switch_test h gk t).1.mpr ⟨d0,a.pair⟩ |>.1
    have ne : t ≠ b := by rintro rfl; apply nn;exact at_side h.pair.2.1 k
    have m : t ∈ atPoint L (flip b (flip b (flip b x i) j) k) := by
      refine Carrier.marked.mpr ⟨a.mem,liftMark ?_⟩
      intro u;unfold Chart.flip
      by_cases uk : u=k
      · subst u;rw [axis_put_self,axis_put_other _ _ _ _ jk,axis_put_other _ _ _ _ ki.symm];exact ink
      rw [axis_put_other _ _ _ _ (Ne.symm uk)]
      by_cases uj : u=j
      · subst u;rw [axis_put_self,axis_put_other _ _ _ _ ij];exact a.second
      rw [axis_put_other _ _ _ _ (Ne.symm uj)]
      by_cases ui : u=i
      · subst u;rw [axis_put_self];exact a.first
      rw [axis_put_other _ _ _ _ (Ne.symm ui)];exact a.off u ui uj uk
    have m' := m
    rw [flip_comm b x i j,flip_comm b (flip b x j) i k] at m'
    have ui := reject h.cov h.cap h.pair h.five h.rb h.rc h.qb h.qc gj gk gi jk ki ij q r m' ne
    rw [flip_comm b x j k,flip_comm b (flip b x k) j i] at m'
    have uj := reject h.cov h.cap h.pair h.five h.rb h.rc h.qb h.qc gk gi gj ki ij jk r p m' ne
    exact a.fixed ⟨ui,uj,d0⟩
  refine Carrier.marked.mpr ⟨a.mem,liftMark ?_⟩
  intro u;unfold Chart.flip
  by_cases uj : u=j
  · subst u;rw [axis_put_self,axis_put_other _ _ _ _ ij];exact a.second
  rw [axis_put_other _ _ _ _ (Ne.symm uj)]
  by_cases ui : u=i
  · subst u;rw [axis_put_self];exact a.first
  rw [axis_put_other _ _ _ _ (Ne.symm ui)]
  by_cases uk : u=k
  · exact uk.symm ▸ dk
  exact a.off u ui uj uk

theorem majorOne {l : Box d} (a : Major L x t b l i j k) (z : Major L x u b l i j k)
    (h : Peak L x b c) (gi : Gold L i x) (gj : Gold L j x) (gk : Gold L k x)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (p : serves L j (flip b x i)) (q : serves L k (flip b x j)) (r : serves L i (flip b x k))
    (m : l=b ∨ l=c) : t=u := by
  obtain ⟨e,se⟩ := completion h.cov h.pair (step_gold gj)
  have ct := double_flip h.cov h.cap h.pair h.five h.rb h.rc h.qb h.qc gi gj ij p se
  have eq := forced h.cov h.pair gj.1.1 (step_gold gk) se jk (h.rb j gj k q)
  have dis : ¬ (edge (axis b k) (switch (axis l k) (axis x k)) = 1 ∧
      edge (axis e k) (switch (axis l k) (axis x k)) = 1) := by
    rw [eq]
    obtain ⟨v,y,n⟩ := h.pair.sides h.cov (step_gold gk)
    have f := at_side h.pair.2.1 k
    have g := at_side h.pair.2.2.1 k
    have test (a z : Side) (u : Cut) (va : isPair a=1) (vz : isPair z=1)
        (nz : a ≠ z) (ma : edge a u=1) (mz : edge z u=1) :
        edge a (switch z u) ≠ 1 ∧ edge z (switch a u) ≠ 1 := by
      cases a <;> cases z <;> try contradiction
      cases u <;> decide +revert +kernel
    have le := test _ _ _ v y n f g
    rcases m with rfl|rfl
    · exact fun w => le.2 w.2
    exact fun w => le.1 w.1
  have pick {s} (ms : Major L x s b l i j k) : s=b ∨ s=e := by
    have w := ms.back h gi gj gk ij jk ki p q r
    apply Classical.byContradiction;intro no
    have := triple4 h.cov w ct.2.1 ct.2.2.1 (fun x => no (.inl x)) (fun x => no (.inr x)) ct.2.2.2
    have := ct.1;omega
  have x1 := a.last;have x2 := z.last
  rcases pick a with f|f <;> rcases pick z with g|g <;> rw [f] at x1 <;> rw [g] at x2
  · exact f.trans g.symm
  · exact (dis ⟨x1,x2⟩).elim
  · exact (dis ⟨x2,x1⟩).elim
  exact f.trans g.symm

end Ternary.Active.Refine.Foot.Offset.Front.HubBox
