import Ternary.HubCyclesDef

namespace Ternary.Active.Refine.Foot.Offset.Front.HubBox
open RG Chart Lower Corner Cascade SupportCode Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x : Window d}
  {b c : Box d}

private noncomputable def arc (L : List (Box d)) (x : Window d) (b : Box d) (i j : Fin d) :=
  if Gold L i x ∧ Gold L j x ∧ i ≠ j ∧ vote L (flip b x i) j = 1 then 1 else 0

private theorem edge_one : arc L x b i j ≠ 0 →
    Gold L i x ∧ Gold L j x ∧ i ≠ j ∧ vote L (flip b x i) j = 1 := by
  unfold arc; split <;> simp_all

private theorem rows (w : Five L) (n : rich L x = 5) (b : Box d) (i : Fin d) :
    sumI (arc L x b i) + g L x i = g L x i * crowd L (flip b x i) := by
  have u (j : Fin d) : arc L x b i j + g L x i * (if j=i then 1 else 0) =
      g L x i * vote L (flip b x i) j := by
    by_cases h : Gold L i x
    · by_cases e : j = i
      · subst j
        have a : serves L i (flip b x i) := keep (step_gold h).1 _
        simp [arc,g,h,vote,a]
      by_cases v : serves L j (flip b x i)
      · simp [arc,g,h,vote,v,e,Ne.symm e,saturated w n h v]
      simp [arc,g,h,vote,v,e]
    simp [arc,g,h]
  have t := congrArg sumI (funext u)
  simp only [sumI_add,sumI_mul,sumI_delta,Nat.mul_one] at t
  exact t

private theorem transpose {r : Nat} (f : Fin d → Fin r → Nat) :
    sumI (fun i => sumI (f i)) = sumI (fun j => sumI (fun i => f i j)) := by
  induction d with
  | zero => simp only [sumI,sumI_zero]
  | succ d ih =>
    change sumI (f 0) + sumI (fun i : Fin d => sumI (f i.succ)) =
      sumI (fun j => f 0 j + sumI (fun i : Fin d => f i.succ j))
    rw [sumI_add,ih (fun i => f i.succ)]

private theorem tally (A : Fin d → Fin d → Nat)
    (f : Fin d → Fin d → Fin d → Nat)
    (path : ∀ i j k, A i j * A j k = f i j k + A i j * A j k * A i k)
    (star : ∀ i j k, A i j * A i k = A i j * (if k=j then 1 else 0) +
      A i j * A j k * A i k + A i k * A k j * A i j)
    (g e : Fin d → Nat) (cnt : sumI (fun i => sumI (A i)) = 2 * sumI g)
    (eq : ∀ i, 2 * (sumI (A i) * sumI (fun j => A j i)) + 4 * sumI (A i) =
      sumI (A i) * sumI (A i) + 9*g i + 3*e i) :
    2*sumI (fun i => sumI (fun j => sumI (f i j))) = 3*sumI g + 3*sumI e := by
  let T := fun i j k => A i j * A j k * A i k
  have two (i) : sumI (A i) * sumI (A i) =
      sumI (A i) + sumI (fun j => sumI (T i j)) + sumI (fun j => sumI (T i j)) := by
    have v (j) : A i j * sumI (A i) =
        A i j + sumI (T i j) + sumI (fun k => T i k j) := by
      have a := congrArg sumI (funext (star i j))
      simp only [sumI_mul,sumI_add,sumI_delta,Nat.mul_one] at a
      exact a
    have a := congrArg sumI (funext v)
    rw [sumI_add,sumI_add,←transpose (T i)] at a
    simpa only [Nat.mul_comm _ (sumI (A i)),sumI_mul] using a
  have walk (i j) : sumI (A j) * A i j = sumI (f i j) + sumI (T i j) := by
    rw [Nat.mul_comm,←sumI_mul,←sumI_add]
    exact congrArg sumI (funext (path i j))
  have sum (j) : sumI (A j) * sumI (fun i => A i j) =
      sumI (fun i => sumI (f i j)) + sumI (fun i => sumI (T i j)) := by
    rw [←sumI_mul,←sumI_add]
    exact congrArg sumI (funext (fun i => walk i j))
  have p := congrArg sumI (funext sum)
  rw [sumI_add,←transpose (fun i j => sumI (f i j)),←transpose (fun i j => sumI (T i j))] at p
  have a := congrArg sumI (funext two)
  have v := congrArg sumI (funext eq)
  simp only [sumI_add,sumI_mul] at a v
  omega

theorem cycle_score (cov : Double L) (w : Five L) (p : Centre L x b c)
    (n : rich L x = 5) (rb : Regular L x b) (rc : Regular L x c)
    (qb : Quiet L x b) (qc : Quiet L x c) :
    2 * cycles L x b = 15 + 3 * balanced L x b ∧ 9 ≤ cycles L x b := by
  let A := arc L x b
  have opp (i j) (hi : Gold L i x) (hj : Gold L j x) (ne : i ≠ j) :
      A i j + A j i = 1 := by
    have t := tournament cov w p n rb rc qb qc hi hj ne
    simp [A,arc,hi,hj,ne,Ne.symm ne]
    split <;> split <;> omega
  have arcs (i j) : A i j + A j i + g L x i * (if j=i then 1 else 0) =
      g L x i * g L x j := by
    by_cases hi : Gold L i x
    · by_cases ne : i = j
      · subst j; simp [A,arc,g,hi]
      by_cases hj : Gold L j x
      · simp [opp i j hi hj ne,g,hi,hj,Ne.symm ne]
      simp [A,arc,g,hi,hj,Ne.symm ne]
    simp [A,arc,g,hi]
  let f := fun i j k => if Triangle L x b i j k then 1 else 0
  have path (i j k) : A i j * A j k = f i j k + A i j * A j k * A i k := by
    by_cases a : A i j = 0
    · have h : ¬Triangle L x b i j k := by
        rintro ⟨u,v,_,t,_,_,p',_⟩
        have one : A i j = 1 := ite_eq_left ⟨u,v,t,p'⟩
        omega
      simp [a,f,h]
    by_cases z : A j k = 0
    · have h : ¬Triangle L x b i j k := by
        rintro ⟨_,u,v,_,t,_,_,p',_⟩
        have one : A j k = 1 := ite_eq_left ⟨u,v,t,p'⟩
        omega
      simp [z,f,h]
    obtain ⟨hi,hj,ij,v⟩ := edge_one a
    obtain ⟨_,hk,jk,u⟩ := edge_one z
    have ik : i ≠ k := by
      intro e; subst k; have := opp i j hi hj ij; omega
    have c' : f i j k = A k i := by
      simp [A,f,Triangle,arc,hi,hj,hk,ij,jk,Ne.symm ik,v,u]
    have aa : A i j = 1 := ite_eq_left (edge_one a)
    have zz : A j k = 1 := ite_eq_left (edge_one z)
    rw [c',aa,zz,Nat.one_mul,Nat.one_mul,opp k i hk hi (Ne.symm ik)]
  have star (i j k) : A i j * A i k = A i j * (if k=j then 1 else 0) +
      A i j * A j k * A i k + A i k * A k j * A i j := by
    by_cases ne : k=j
    · subst k; have z : A j j = 0 := by simp [A,arc]
      by_cases a : A i j = 0
      · simp [a]
      have aa : A i j = 1 := ite_eq_left (edge_one a)
      simp [aa,z]
    by_cases a : A i j = 0
    · simp [a]
    by_cases z : A i k = 0
    · simp [z,ne]
    have aa : A i j = 1 := ite_eq_left (edge_one a)
    have zz : A i k = 1 := ite_eq_left (edge_one z)
    have pair := opp j k (edge_one a).2.1 (edge_one z).2.1 (Ne.symm ne)
    simp [aa,zz,ne,pair]
  let E := fun i => if Gold L i x ∧ crowd L (flip b x i) = 3 then 1 else 0
  have e (i) : 2 * (sumI (A i) * sumI (fun j => A j i)) + 4 * sumI (A i) =
      sumI (A i) * sumI (A i) + 9*g L x i + 3*E i := by
    have a := congrArg sumI (funext (arcs i))
    rw [sumI_add,sumI_add,sumI_mul,sumI_delta,sumI_mul,show sumI (g L x) = 5 from n] at a
    have r : sumI (A i) + g L x i = g L x i * crowd L (flip b x i) := rows w n b i
    by_cases h : Gold L i x
    · have m := (profile cov p h (five w n)).2
      simp [g,h] at a r
      rcases (show crowd L (flip b x i) = 2 ∨ crowd L (flip b x i) = 3 ∨
          crowd L (flip b x i) = 4 by omega) with t|t|t
      · have o : sumI (A i) = 1 := by omega
        have l : sumI (fun j => A j i) = 3 := by omega
        simp [E,g,h,t,o,l]
      · have o : sumI (A i) = 2 := by omega
        have l : sumI (fun j => A j i) = 2 := by omega
        simp [E,g,h,t,o,l]
      · have o : sumI (A i) = 3 := by omega
        have l : sumI (fun j => A j i) = 1 := by omega
        simp [E,g,h,t,o,l]
    have o : sumI (A i) = 0 := by simpa [g,h] using r
    simp [E,g,h,o]
  have cnt : sumI (fun i => sumI (A i)) = 2 * sumI (g L x) := by
    have t (i) : sumI (A i) + g L x i = g L x i * crowd L (flip b x i) := rows w n b i
    have a := congrArg sumI (funext t)
    rw [sumI_add,show sumI (g L x) = 5 from n,score cov w p n rb rc qb qc] at a
    rw [show sumI (g L x) = 5 from n]
    omega
  have c' := tally A f path star (g L x) E cnt e
  rw [show sumI (g L x) = 5 from n] at c'
  have u : 2 * cycles L x b = 15 + 3 * balanced L x b := c'
  have := odd cov w p n rb rc qb qc
  exact ⟨u,by omega⟩

end Ternary.Active.Refine.Foot.Offset.Front.HubBox
