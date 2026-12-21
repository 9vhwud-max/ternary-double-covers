import Ternary.HubBoxFull

namespace Ternary.Active.Refine.Foot.Offset.Front.HubBox
open Chart Lower Corner Cascade SupportCode Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d}
  {b c e f : Box d}

theorem alternate (cov : Double L) (w : Five L) (p : Centre L x b c)
    (n : rich L x = 5) (rb : Regular L x b) (rc : Regular L x c)
    (h : Gold L i x) (k : Fin d) :
    vote L (flip b x i) k + vote L (flip c x i) k =
      g L x k + (if k=i then 1 else 0) := by
  have le (j) : vote L (flip b x i) j + vote L (flip c x i) j ≤
      g L x j + (if j=i then 1 else 0) := by
    by_cases u : j=i
    · subst j; simp [g,h,vote]; split <;> split <;> omega
    by_cases a : serves L j (flip b x i)
    · have r := saturated w n h a
      have no : ¬serves L j (flip c x i) := by
        intro t
        obtain ⟨e,m⟩ := completion cov p (step_gold h)
        have s : Third L x c b i e := ⟨m.2.1,m.1,m.2.2.2,m.2.2.1⟩
        have f := forced cov p h.1.1 (step_gold r) m (Ne.symm u) (rb i h j a)
        have z := forced cov p.swap h.1.1 (step_gold r) s (Ne.symm u) (rc i h j t)
        exact (p.sides cov (step_gold r)).2.2 (z.symm.trans f)
      simp [vote,g,a,no,r]
    by_cases t : serves L j (flip c x i)
    · simp [vote,g,a,t,saturated w n h t]
    simp [vote,a,t]
  apply full_sum le _ k
  rw [sumI_add,sumI_add,sumI_delta,show sumI (g L x) = 5 from n]
  exact (profile cov p h (five w n)).1

theorem carriers (cov : Double L) (w : Five L) (p : Centre L x b c)
    (n : rich L x = 5) (rb : Regular L x b) (rc : Regular L x c)
    (h : Gold L i x) (t : Third L x b c i e) (q : Gold L j x) :
    isPair (axis e j) = 1 ∧ (j ≠ i →
      (axis e j = axis c j ↔ serves L j (flip b x i)) ∧
      (axis e j = axis b j ↔ serves L j (flip c x i))) := by
  by_cases ji : j=i
  · subst j
    have k := step_gold h
    have sk : Step L i (flip b x i) := ⟨keep k.1 _,by unfold Chart.flip; rw [put_twice,k.2]⟩
    have nz : count L (flip b x i) ≠ 0 := by
      have m := t.2.2.1
      rw [←point_size]; intro l; rw [List.length_eq_zero_iff.mp l] at m; contradiction
    have bit : Free.bit L (flip b x i) i ≠ 0 := by simp [Free.bit,nz,sk.2,sk.1.1.1]
    exact ⟨(Free.complete cov bit t.2.2.1 t.2.2.1).1,fun z => (z rfl).elim⟩
  have s := step_gold q
  obtain ⟨a,b',ne⟩ := p.sides cov s
  have u : serves L j (flip b x i) → axis e j = axis c j :=
    fun o => forced cov p h.1.1 s t (Ne.symm ji) (rb i h j o)
  have v : serves L j (flip c x i) → axis e j = axis b j :=
    fun o => forced cov p.swap h.1.1 s ⟨t.2.1,t.1,t.2.2.2,t.2.2.1⟩ (Ne.symm ji) (rc i h j o)
  have l := alternate cov w p n rb rc h j
  simp only [vote,g,q,ji,ite_true,ite_false] at l
  by_cases j1 : serves L j (flip b x i)
  · rw [u j1,b'];simp [j1,Ne.symm ne] at l ⊢; grind
  have j2 : serves L j (flip c x i) := by
    apply Classical.byContradiction; intro k
    simp [j1,k] at l
  rw [v j2,a]
  simp [j1,j2,ne]

theorem seven (cov : Double L) (w : Five L) (p : Centre L x b c)
    (n : rich L x = 5) (rb : Regular L x b) (rc : Regular L x c) :
    ∃ T : Fin d → Box d,
      (∀ i, Gold L i x → T i ∈ L ∧ Third L x b c i (T i)) ∧
      (∀ i j, Gold L i x → Gold L j x → i ≠ j → T i ≠ T j) ∧
      (∀ j, Gold L j x → isPair (axis b j) = 1 ∧ isPair (axis c j) = 1 ∧
        ∀ i, Gold L i x → isPair (axis (T i) j) = 1) := by
  let T := fun i => if h : Gold L i x then Classical.choose (completion cov p (step_gold h)) else b
  have m (i) (h : Gold L i x) : Third L x b c i (T i) := by
    simp only [T,dite_eq_left h]; exact Classical.choose_spec (completion cov p (step_gold h))
  refine ⟨T,fun i h => ⟨(Carrier.marked.mp (m i h).2.2.1).1,m i h⟩,
    fun i j h q => apart p (m i h) (m j q),fun j q => ?_⟩
  have u := p.sides cov (step_gold q)
  exact ⟨u.1,u.2.1,fun i h => (carriers cov w p n rb rc h (m i h) q).1⟩

end Ternary.Active.Refine.Foot.Offset.Front.HubBox
