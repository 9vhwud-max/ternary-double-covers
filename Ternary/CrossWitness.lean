import Ternary.CrossHybrid

namespace Ternary.Active.Refine.Foot.Offset.Free.Cross
open Lower Chart SupportCode Carrier Dual
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {b c : Box d}
  {p : Pair d} {C : List (Pair d)}

def Spine (L : List (Box d)) (x : Window d) (b c : Box d) :=
  ∃ i e, bit L x i ≠ 0 ∧ e ≠ b ∧ e ≠ c ∧ e ∈ atPoint L (flip b x i) ∧
    e ∈ atPoint L (flip c x i) ∧ 3 ≤ deg L (flip b x i) ∧ 3 ≤ deg L (flip c x i) ∧
    9 ≤ pairs b + pairs e ∧ 9 ≤ pairs c + pairs e ∧ 14 ≤ pairs b + pairs c + pairs e

theorem stiff (cov : Double L) (r : due L x ≠ 0) (s : First L (b,c) x)
    (t : deg L x = 4) : Spine L x b c := by
  have a : b ∈ atPoint L x := (first_mem s).1
  have g : c ∈ atPoint L x := (first_mem s).2
  have u := physical cov a; have v := physical cov g
  have h := hot r
  have k := nz r
  have par : count L x % 4 + 2 * carry L x = 2 := carry_formula cov x
  unfold Hot at h
  have n : count L x = 2 := by omega
  have q : atPoint L x = [b,c] := by
    obtain ⟨T,e,m⟩ := s
    rw [e]
    rw [←point_size,e,List.length_cons] at n
    obtain ⟨z,f⟩ := List.length_eq_one_iff.mp (show T.length = 1 by omega)
    subst T; simp at m; rw [m]
  have sum : takeIn L 4 x = get L b x + get L c x := by
    simp [takeIn,flow,q,show 4 ≤ pairs b by omega,show 4 ≤ pairs c by omega,
      total_cons,total_nil]
  have j : ∃ i, bit L x i ≠ 0 ∧ 3 ≤ deg L (flip b x i) ∧ 3 ≤ deg L (flip c x i) := by
    apply Classical.byContradiction; intro no
    have w : 2 * deg L x ≤ get L b x + get L c x := by
      unfold deg get
      rw [←sumI_mul,←sumI_add]
      apply sumI_mono; intro i
      by_cases z : bit L x i = 0
      · simp [z]
      rw [←Nat.mul_add,Nat.mul_comm 2]
      apply Nat.mul_le_mul_left
      apply ordinary cov a g z (by omega) (by omega)
      have f : ¬(3 ≤ deg L (flip b x i) ∧ 3 ≤ deg L (flip c x i)) :=
        fun m => no ⟨i,z,m⟩
      omega
    unfold due at r; rw [sum] at r; omega
  obtain ⟨i,z,w,f⟩ := j
  obtain ⟨e,eb,ec,m,o⟩ := common_third cov a g z
  have p := crossed cov q z m o
  have := three_slots cov q z
  exact ⟨i,e,z,eb,ec,m,o,w,f,by omega,by omega,by omega⟩

theorem shape (cov : Double L) (s : Residual L p) :
    ∃ x, Seen L p x ∧ due L x ≠ 0 ∧
      ((5 ≤ pairs p.1 ∧ 5 ≤ pairs p.2 ∧ (5 ≤ width L x p ∨ 10 ≤ deg L x)) ∨
       (deg L x = 4 ∧ Spine L x p.1 p.2)) := by
  obtain ⟨x,m,r⟩ := s
  refine ⟨x,m,r,?_⟩
  have a := large cov r
  by_cases t : deg L x = 4
  · exact .inr ⟨t,stiff cov r m.1 t⟩
  have u := physical cov (first_mem m.1).1
  have v := physical cov (first_mem m.1).2
  refine .inl ⟨by omega,by omega,?_⟩
  by_cases n : count L x = 2
  · left
    have q : atPoint L x = [p.1,p.2] := by
      obtain ⟨T,e,w⟩ := m.1
      rw [e]
      rw [←point_size,e,List.length_cons] at n
      obtain ⟨z,f⟩ := List.length_eq_one_iff.mp (show T.length = 1 by omega)
      subst T; simp at w; rw [w]
    have g (i : Fin d) : share L x p i = bit L x i := by
      by_cases h : bit L x i = 0
      · simp [share,h]
      obtain ⟨f,z,_⟩ := Orbit.cert h
      have ne := Stream.separated cov (show Stream.Uses L (rank L i) i x from ⟨rfl,f,none,z⟩) q
      exact ite_eq_left ne
    rw [width,funext g]; exact (show 5 ≤ deg L x by omega)
  right
  have h := hot r
  have k := nz r
  have par : count L x % 4 + 2 * carry L x = 2 := carry_formula cov x
  unfold Hot at h; omega

end Ternary.Active.Refine.Foot.Offset.Free.Cross
