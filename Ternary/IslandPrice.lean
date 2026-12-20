import Ternary.CascadeDefs
import Ternary.TripodPressure

/-! At a fixed star layer we can still use the full two-axis parity test:
filter the chosen marks, not the original box multiplicities. A star
fixed by a chosen line cannot be used by a crossing line. -/
namespace Ternary.Active.Refine.Cascade
open Lower Chart Foot
variable {d : Nat} {L : List (Box d)} {K B : Window d → Nat}
    {M : Fin d → Window d → Nat} {A : Fin d → Prop} {i j : Fin d}

private theorem star_breadth (D : Double L) (r : Runs L K M)
    (star : ∀ i x, M i x ≠ 0 → ¬A i ∧ axis x i = none)
    (x : Window d) (m : M i x ≠ 0) :
    breadth M i x + h A x ≤ size A + 1 := by
  classical
  have c (j) : seen M i j x + (if ¬A j ∧ axis x j = none then 1 else 0) ≤
      (if ¬A j then 1 else 0) + (if j=i then 1 else 0) := by
    by_cases v : seen M i j x = 0
    · rw [v]; split <;> split <;> simp_all
    have le : seen M i j x ≤ 1 := by
      apply Nat.le_trans (seen_le r m j)
      unfold component; split <;> omega
    obtain ⟨u,nz⟩ := meeting v
    let y := put x i u
    obtain ⟨t,mt⟩ : ∃ t, M j (put y j t) ≠ 0 := by
      apply Classical.byContradiction; intro z
      have f (t) : M j (put y j t) = 0 := Classical.byContradiction fun e => z ⟨t,e⟩
      change allAt j (M j) y ≠ 0 at nz
      simp [allAt,sum4,sum3,f] at nz
    obtain ⟨aj,tj⟩ := star j _ mt
    rw [ite_eq_left aj]
    by_cases eq : j=i
    · rw [ite_eq_left eq]; split <;> omega
    have no : axis x j ≠ none := by
      intro hv
      have e : axis y j = t := by
        rw [axis_put_self] at tj
        rw [axis_put_other x i j u (Ne.symm eq),hv,tj]
      rw [←e,put_back] at mt
      have b := (r.grid D).one i j (Ne.symm eq) y ((r.grid D).marked j y mt)
      have a : allAt i (M i) y = M i x := by
        rw [←r.own D x ((r.grid D).marked i x m) i]
        simp only [y,allAt,sum4,sum3,put_twice]
      rw [a] at b
      change allAt j (M j) y ≠ 0 at nz
      omega
    simpa [no,eq] using le
  have t := sumI_mono c
  rw [sumI_add,sumI_add,sumI_delta] at t
  exact t

private theorem star_up (x : Window d) (a : ¬A i) (e : axis x i ≠ none) :
    h A (put x i none) = h A x + 1 := by
  classical
  have v (j) : (if ¬A j ∧ axis (put x i none) j = none then 1 else 0) =
      (if ¬A j ∧ axis x j = none then 1 else 0)+(if j=i then 1 else 0) := by
    by_cases n : j=i
    · subst j; simp [axis_put_self,a,e]
    simp [axis_put_other _ _ _ _ (Ne.symm n),n]
  unfold h; rw [funext v,sumI_add,sumI_delta]

private noncomputable def trim (A : Fin d → Prop) (n : Nat)
    (M : Fin d → Window d → Nat) (i : Fin d) (x : Window d) :=
  if h A x = n+1 then M i x else 0

private theorem trim_runs (D : Double L) (p : Pick L A M B) (n : Nat) :
    ∃ J, Runs L J (trim A n M) := by
  let J (x) := if count L x = 0 ∧ h A x ≠ n+1 then 0 else Keep L A B x
  refine ⟨J,?_,?_,?_⟩
  · intro x
    unfold J; split
    · omega
    exact p.run.binary x
  · intro x
    by_cases z : h A x = n+1
    · simp [trim,z,J,p.run.mark]
    by_cases q : count L x = 0 <;> simp [trim,z,J,emptyAt,q,sumI_zero]
  intro i x m
  unfold trim at m
  split at m
  · rename_i e
    obtain ⟨a,v⟩ := p.run.stays i x m
    refine ⟨a,fun u => ?_⟩
    unfold J
    split
    · rename_i no
      have f : M i (put x i u) = M i x := by
        rw [←p.run.own D _ no.1 i,←p.run.own D x ((p.run.grid D).marked i x m) i]
        simp only [allAt,sum4,sum3,put_twice]
      have hu := (p.star i (put x i u) (f ▸ m)).2
      rw [axis_put_self] at hu
      have b : put x i u = x := by rw [hu,←(p.star i x m).2,put_back]
      exact False.elim (no.2 (by rw [b,e]))
    exact v u
  contradiction

private theorem trim_pos (D : Double L) (p : Pick L A M B)
    (n : Nat) (x : Window d) (pos : count L x ≠ 0) :
    degree (trim A n M) x = if h A x = n then degree M x else 0 := by
  have a (i u) : trim A n M i (put x i u) =
      (if h A x = n then M i (put x i u) else 0) := by
    by_cases m : M i (put x i u) = 0
    · simp [trim,m]
    obtain ⟨na,e⟩ := p.star i _ m
    rw [axis_put_self] at e
    subst u
    have no : axis x i ≠ none := by
      intro en; rw [←en,put_back] at m; exact pos ((p.run.grid D).marked i x m)
    simp [trim,star_up x na no]
  by_cases z : h A x = n <;> simp [degree,allAt,sum4,sum3,a,z,sumI_zero]

/-- At most size A - n directions are available at the n-star layer. -/
theorem layer_second (D : Double L) (p : Pick L A M B) (n : Nat) :
    3*census 1 1 (fun x => if h A x = n then occupied L x * (degree M x * degree M x) else 0) ≤
    (2*(size A - n)+1)*census 1 1 (fun x => if h A x = n then occupied L x * degree M x else 0) := by
  let F := trim A n M
  obtain ⟨J,r⟩ := trim_runs D p n
  change Runs L J F at r
  have star (i x) (m : F i x ≠ 0) : ¬A i ∧ axis x i = none := by
    unfold F trim at m
    split at m
    · exact p.star i x m
    contradiction
  have b (i x) : F i x * breadth F i x ≤ (size A-n) * F i x := by
    by_cases m : F i x = 0
    · simp [m]
    have u := star_breadth D r star x m
    have e : h A x = n+1 := by
      unfold F trim at m
      split at m
      · assumption
      contradiction
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  have c := sumI_mono fun i => census_mono 1 1 (b i)
  simp only [census_mul,sumI_mul] at c
  have mark : sumI (fun i => census 1 1 (F i)) = subtotal J (emptyAt L) := by
    rw [←census_sumI 1 1 F]; simp only [r.mark,subtotal]
  rw [mark] at c
  have cap := Nat.le_trans (breadth_upper D r)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 c) _)
  have atx (x) :
      degree F x = (if h A x = n then occupied L x * degree M x else 0) + J x * emptyAt L x ∧
      degree F x * degree F x =
        (if h A x = n then occupied L x * (degree M x * degree M x) else 0) + J x * emptyAt L x := by
    by_cases z : count L x = 0
    · rcases (show J x = 0 ∨ J x = 1 by have := r.binary x; omega) with e|e <;>
        simp [occupied,emptyAt,z,r.hole D x z,e]
    have u : degree F x = if h A x = n then degree M x else 0 := trim_pos D p n x z
    by_cases k : h A x = n <;> simp [occupied,emptyAt,z,u,k]
  have m1 := r.balance
  rw [funext (fun x => (atx x).1),census_add] at m1
  rw [funext (fun x => (atx x).2),census_add] at cap
  unfold subtotal at cap m1
  rw [Nat.add_mul,Nat.one_mul,show
    census 1 1 (fun x => if h A x = n then occupied L x * degree M x else 0)
      = 3*census 1 1 (fun x => J x * emptyAt L x) by omega]
  rw [Nat.mul_assoc,Nat.mul_left_comm (size A - n) 3]
  omega

/-- Second moment on the occupied part of the n-star layer of a five-axis block. -/
theorem second (D : Double L) (p : Pick L A M B) (five : size A=5) (n : Nat) (lo : n ≤ 2) :
    3*census 1 1 (fun x => if h A x = n then occupied L x * (degree M x * degree M x) else 0) ≤
    (11-2*n)*census 1 1 (fun x => if h A x = n then occupied L x * degree M x else 0) := by
  simpa only [show 2*(size A-n)+1 = 11-2*n by omega] using layer_second D p n

end Ternary.Active.Refine.Cascade
