import Ternary.FullFold

namespace Ternary.Active.Refine.Foot.Offset
open Lower Chart SupportCode Corner
variable {d : Nat} {L : List (Box d)} {r : Nat} {K : Window d → Prop}
  {x : Window d} {i j k : Fin d}

structure Saturated (L : List (Box d)) (r : Nat) (K : Window d → Prop) : Prop where
  double : Double L
  five : Five L
  closed : ∀ {x i}, K x → rank L i=r → ∀ u, K (put x i u)
  light : ∀ {x}, K x → count L x ≤ 2
  purely : ∀ {x i}, K x → rank L i=r → serves L i x → pure L i (put x i none)

namespace Saturated
variable (f : Saturated L r K)
include f

private theorem voting (hx : K x) (ri : rank L i = r) (rj : rank L j = r) (hi : serves L i x) :
    field L j x % 2 = vote L x j := by
  classical
  by_cases hj : serves L j x
  · simp [vote,hj,hj.1.1]
  suffices n : field L j x % 2 ≠ 1 by simp [vote,hj]; omega
  intro odd; apply hj
  refine ⟨⟨odd,fun k p => by rw [rj,←ri]; exact hi.1.2 k p⟩,?_⟩
  apply Classical.byContradiction; intro no
  have e (u) : count L (put x j u) = 2 := by
    have := f.light (f.closed hx rj u)
    have n : count L (put x j u) ≠ 0 := fun z => no ⟨u,z⟩
    have := (on_line f.double j x u).2; omega
  have := line_mod f.double x j
  simp [allAt,sum4,sum3,e,odd] at this

theorem twice (hx : K x) (ri : rank L i=r) (rj : rank L j=r) (ij : i ≠ j)
    (hi : serves L i x) {a b c : Fin 3} (t : Triple a b c) :
    vote L (put x i (some a)) j + vote L (put x i (some b)) j + vote L (put x i (some c)) j = 2 := by
  classical
  have p := f.purely hx ri hi
  obtain ⟨e,u,s⟩ := rivalry f.five p.1 ij (same_component (ri.trans rj.symm))
  rw [put_twice] at s
  have v (u) := f.voting (f.closed hx ri u) ri rj (keep hi u)
  have g := field_line L x j i (Ne.symm ij)
  have q := reorder t (fun u => field L j (put x i u))
  rw [sum4] at q
  have pos : ∃ z : Fin 3, field L j (put x i (some z)) % 2 = 1 := by
    cases u with
    | none => have := s.1.1; omega
    | some z => exact ⟨z,s.1.1⟩
  obtain ⟨z,zp⟩ := pos
  have all : z=a ∨ z=b ∨ z=c := by unfold Triple at t; omega
  rw [←v,←v,←v]
  rcases all with rfl|rfl|rfl <;> omega

theorem grow (hx : K x) (ri : rank L i=r) (rj : rank L j=r) (ij : i ≠ j)
    (hi : serves L i x) {a b c : Fin 3} (t : Triple a b c)
    (off : ¬serves L j (put x i (some c))) :
    serves L j (put x i (some a)) ∧ serves L j (put x i (some b)) := by
  classical
  have p := f.twice hx ri rj ij hi t
  by_cases u : serves L j (put x i (some a)) <;>
    by_cases v : serves L j (put x i (some b)) <;> simp [vote,u,v,off] at p ⊢

theorem other (hx : K x) (ri : rank L i=r) (rj : rank L j=r) (ij : i ≠ j)
    (hi : serves L i x) (hj : serves L j x) :
    ∃ a b c : Fin 3, axis x i = some a ∧ Triple a b c ∧ serves L j (put x i (some b)) := by
  classical
  cases e : axis x i with
  | none =>
    have y := f.purely hx ri hi
    rw [←e,put_back] at y
    exact False.elim (ij (y.2.2 j hj.1.1).symm)
  | some a =>
    obtain ⟨b,c,t⟩ : ∃ b c, Triple a b c := by
      rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl|rfl|rfl
      · exact ⟨1,2,by unfold Triple; decide⟩
      · exact ⟨0,2,by unfold Triple; decide⟩
      · exact ⟨0,1,by unfold Triple; decide⟩
    by_cases s : serves L j (put x i (some b))
    · exact ⟨a,b,c,rfl,t,s⟩
    have q := f.twice hx ri rj ij hi t
    rw [←e,put_back] at q
    refine ⟨a,c,b,rfl,⟨t.2.1,t.1,Ne.symm t.2.2⟩,?_⟩
    apply Classical.byContradiction; intro no
    simp [vote,hj,s,no] at q

theorem low (hx : K x) (ri : rank L i=r) (hi : serves L i x) :
    ∃ c : Fin 3, crowd L (put x i (some c)) ≤ 3 := by
  have p := f.purely hx ri hi
  obtain ⟨a,b,c,u,_,_,hb,_,_,_,sz⟩ := p.1.2.2.2.2
  simp only [put_twice] at hb sz
  cases b with
  | none => have := p.1.2.1; omega
  | some b => refine ⟨b,?_⟩; unfold pattern at sz; omega

theorem two_off (hx : K x) (ri : rank L i=r) (hi : serves L i x) (low : crowd L x ≤ 3) :
    ∃ j k, rank L j=r ∧ rank L k=r ∧ j ≠ k ∧ i ≠ j ∧ i ≠ k ∧
      ¬serves L j x ∧ ¬serves L k x := by
  classical
  have p := f.purely hx ri hi
  have seek (v : Fin d) :
      ∃ j, rank L j=r ∧ v ≠ j ∧ i ≠ j ∧ ¬serves L j x := by
    apply Classical.byContradiction; intro no
    have b (j) : rival L i (put x i none) j + (if j=i then 1 else 0) ≤
        vote L x j + (if j=v then 1 else 0) := by
      by_cases e : j=i
      · subst j; simp [vote,hi,rival,(keep hi none).1.1]
      rw [ite_eq_right e,Nat.add_zero]
      unfold rival; split
      · rename_i z
        obtain ⟨_,_,u,q⟩ := z
        rw [put_twice] at q
        have a := keep hi u
        have eq := Nat.le_antisymm (q.1.2 i a.1.1) (a.1.2 j q.1.1)
        by_cases jv : j=v
        · simp [jv]
        have y : serves L j x := Classical.byContradiction fun n =>
          no ⟨j,eq.trans ri,Ne.symm jv,Ne.symm e,n⟩
        simp [vote,y]
      exact Nat.zero_le _
    have s := sumI_mono b
    rw [sumI_add,sumI_add,sumI_delta,sumI_delta,p.1.2.2.2.1] at s
    unfold crowd at low; omega
  obtain ⟨j,rj,_,ij,off⟩ := seek i
  obtain ⟨k,rk,jk,ik,no⟩ := seek j
  exact ⟨j,k,rj,rk,jk,ij,ik,off,no⟩

end Saturated
end Ternary.Active.Refine.Foot.Offset
