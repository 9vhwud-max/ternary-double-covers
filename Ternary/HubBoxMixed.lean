import Ternary.HubBoxScore

/-! The mixed corners stay in the island. At a light mixed corner the
two simultaneous marks must disagree on every productive coordinate. -/

namespace Ternary.Active.Refine.Foot.Offset.Front.HubBox
open Chart Lower Corner Cascade SupportCode Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d}
  {b c e f : Box d}

private theorem move (m : e ∈ atPoint L x) (t : axis e i = axis b i) :
    e ∈ atPoint L (flip b x i) := by
  have q := Free.Cross.move m i
  unfold Chart.flip at *
  rw [t] at q
  exact q

private theorem stable (a : Step L j x) (b : Box d) : Step L j (flip b x j) := by
  exact ⟨keep a.1 _,by unfold Chart.flip; rw [put_twice,a.2]⟩

theorem opposed (cov : Double L) (w : Five L) (p : Centre L x b c)
    (n : rich L x = 5) (rb : Regular L x b) (rc : Regular L x c)
    (qb : Quiet L x b) (qc : Quiet L x c)
    (hi : Gold L i x) (hj : Gold L j x) (ne : i ≠ j)
    (u : serves L j (flip b x i)) : serves L i (flip c x j) := by
  have t := tournament cov w p n rb rc qb qc hi hj ne
  have h := alternate cov w p n rb rc hj i
  simp only [vote,u,ite_true,g,hi,ite_eq_right ne] at t h
  apply Classical.byContradiction; intro no
  simp only [ite_eq_right no,Nat.add_zero] at h
  omega

theorem mixed {K : Window d → Nat} (cl : ClosedOn L K) (cov : Double L)
    (w : Five L) (p : Centre L x b c) (n : rich L x = 5)
    (rb : Regular L x b) (rc : Regular L x c) (qb : Quiet L x b) (qc : Quiet L x c)
    (hi : Gold L i x) (hj : Gold L j x) (ne : i ≠ j)
    (u : serves L j (flip b x i))
    (t : Third L x b c i e) (s : Third L x b c j f) :
    let y := flip c (flip b x i) j
    K y = K x ∧ Step L i y ∧ Step L j y ∧ e ≠ f ∧
    e ∈ atPoint L y ∧ f ∈ atPoint L y ∧
    (count L y = 2 → ∀ k, k ≠ i → k ≠ j → Gold L k x → serves L k y →
      vote L (flip b x i) k + vote L (flip b x j) k = 1) := by
  let y := flip c (flip b x i) j
  have v := opposed cov w p n rb rc qb qc hi hj ne u
  have eq : y = flip b (flip c x j) i := by
    unfold y Chart.flip
    rw [axis_put_other _ _ _ _ ne,axis_put_other _ _ _ _ ne.symm,put_comm _ _ _ _ _ ne]
  have ki : K y = K x := by
    exact (cl _ _ u _).trans (cl _ _ (step_gold hi).1 _)
  have pj : Step L j y := stable (rb i hi j u) c
  have pi : Step L i y := by rw [eq]; exact stable (rc j hj i v) b
  have ma : e ∈ atPoint L y :=
    move t.2.2.1 (forced cov p hi.1.1 (step_gold hj) t ne (rb i hi j u))
  have mb : f ∈ atPoint L y := by
    rw [eq]
    have m : Third L x c b j f := ⟨s.2.1,s.1,s.2.2.2,s.2.2.1⟩
    exact move s.2.2.2 (forced cov p.swap hj.1.1 (step_gold hi) m ne.symm (rc j hj i v))
  have apart' := apart p t s ne
  refine ⟨ki,pi,pj,apart',ma,mb,?_⟩
  intro l k a z r q
  have diff : axis e k ≠ axis f k := by
    change count L y = 2 at l
    obtain ⟨m,n',row⟩ := two l
    have sp := Carrier.split cov row q
    simp only [row,List.mem_cons,List.not_mem_nil,or_false] at ma mb
    grind
  have ae := (carriers cov w p n rb rc hi t r).2 a
  have af := (carriers cov w p n rb rc hj s r).2 z
  have re := alternate cov w p n rb rc hi k
  have rf := alternate cov w p n rb rc hj k
  simp only [vote,g,r,ite_true,ite_eq_right a,ite_eq_right z] at re rf ⊢
  grind

end Ternary.Active.Refine.Foot.Offset.Front.HubBox
