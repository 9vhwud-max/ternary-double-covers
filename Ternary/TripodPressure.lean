import Ternary.FootSizePair
import Ternary.LineEnergy

/-! Count the directions meeting each chosen line, not just its three
positive vertices. A direction that misses the line receives no credit. -/
namespace Ternary.Active.Refine.Foot
open Chart Lower
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {M : Fin d → Window d → Nat} {i j : Fin d}

private def flag (n : Nat) := if n = 0 then 0 else 1

def seen (M : Fin d → Window d → Nat) (i j : Fin d) (x : Window d) :=
  flag (allAt i (allAt j (M j)) x)

def breadth (M : Fin d → Window d → Nat) (i : Fin d) (x : Window d) :=
  sumI (fun j => seen M i j x)

def rich (M : Fin d → Window d → Nat) (i : Fin d) (x : Window d) :=
  if 5 ≤ breadth M i x then M i x else 0

private theorem spread (f g : Window d → Nat) (i j : Fin d)
    (a : ∀ x u, g (put x i u) = g x) (b : ∀ x u, g (put x j u) = g x) :
    census 1 1 (fun x => allAt i (allAt j f) x * g x) =
      16 * census 1 1 (fun x => f x * g x) := by
  have step (t : Fin d) (p : Window d → Nat) (k : ∀ x u, g (put x t u) = g x) :
      (fun x => allAt t p x * g x) = allAt t (fun x => p x * g x) := by
    funext x
    simp only [allAt,sum4,sum3,k,Nat.add_mul]
  rw [step i _ a,step j _ b,average,average]; omega

private theorem still (f : Window d → Nat) (ne : i ≠ j) (x : Window d) (u : Cut) :
    allAt i (allAt j f) (put x i u) = allAt i (allAt j f) x ∧
    allAt i (allAt j f) (put x j u) = allAt i (allAt j f) x := by
  simp only [allAt,sum4,sum3,put_twice,put_comm x j i _ _ (Ne.symm ne),and_self]

private theorem plane (a b : Nat) (p : 3 ≤ a → b ≤ 1) (q : 3 ≤ b → a ≤ 1) :
    a*b ≤ a*flag b + b*flag a := by
  by_cases u : a = 0
  · simp [u]
  by_cases v : b = 0
  · simp [v]
  simp only [flag,ite_eq_right u,ite_eq_right v,Nat.mul_one]
  rcases (show a = 1 ∨ a = 2 ∨ b = 1 by omega) with h|h|h
  · rw [h,Nat.one_mul]; omega
  · rw [h]; omega
  rw [h,Nat.mul_one]; omega

private theorem cross (h : Double L) (r : Runs L K M) (i j : Fin d) :
    census 1 1 (fun x => allAt i (M i) x * allAt j (M j) x) ≤
      subtotal (M i) (seen M i j) + subtotal (M j) (seen M j i) +
        2 * census 1 1 (M i) * (if j = i then 1 else 0) := by
  by_cases ji : j = i
  · subst j
    have f (x) : allAt i (M i) x * allAt i (M i) x = allAt i (M i) x := by
      rcases (show allAt i (M i) x=0 ∨ allAt i (M i) x=1 from by have := r.unit h i x; omega)
        with e|e <;> simp [e]
    have g (x) : M i x * seen M i i x = M i x := by
      by_cases z : M i x = 0
      · simp [z]
      have nz : allAt i (M i) x ≠ 0 := by
        rw [r.own h x ((r.grid h).marked i x z)]; exact z
      have a (u) : allAt i (M i) (put x i u) = allAt i (M i) x := by
        simp only [allAt,sum4,sum3,put_twice]
      unfold seen flag
      rw [allAt]
      simp only [sum4,sum3,a]
      split <;> omega
    simp only [subtotal,f,g,average,ite_true,Nat.mul_one]
    change 4 * census 1 1 (M i) ≤ census 1 1 (M i) + census 1 1 (M i) + 2*census 1 1 (M i)
    omega
  have ij := Ne.symm ji
  let A := allAt j (allAt i (M i))
  let B := allAt i (allAt j (M j))
  have e := census_mono 1 1 fun x => plane (B x) (A x)
    (perp (r.grid h) h ji x) (perp (r.grid h) h ij x)
  have a := still (M i) ji
  have b := still (M j) ij
  change census 1 1 (fun x => B x * A x) ≤ census 1 1 (fun x => B x * seen M j i x + A x * seen M i j x) at e
  rw [census_add,spread (M j) A i j (fun x u => (a x u).2) (fun x u => (a x u).1),
    spread (M j) (seen M j i) i j (fun x u => congrArg flag (a x u).2)
      (fun x u => congrArg flag (a x u).1),
    spread (M i) (seen M i j) j i (fun x u => congrArg flag (b x u).2)
      (fun x u => congrArg flag (b x u).1)] at e
  rw [line_swap j (allAt i (M i)) (M j),ite_eq_right ji]
  unfold subtotal
  unfold A at e
  omega

private theorem swap {n : Nat} (f : Fin d → Fin n → Nat) :
    sumI (fun i => sumI (f i)) = sumI (fun j => sumI (fun i => f i j)) := by
  induction d with
  | zero => simp only [sumI,sumI_zero]
  | succ d ih =>
    change sumI (f 0) + sumI (fun i : Fin d => sumI (f i.succ)) =
      sumI (fun j => f 0 j + sumI (fun i : Fin d => f i.succ j))
    rw [sumI_add,ih (fun i => f i.succ)]

theorem breadth_upper (h : Double L) (r : Runs L K M) :
    census 1 1 (fun x => degree M x * degree M x) ≤
      2 * sumI (fun i => subtotal (M i) (breadth M i)) + 2 * subtotal K (emptyAt L) := by
  have c := sumI_mono fun i => sumI_mono fun j => cross h r i j
  simp only [sumI_add,sumI_mul,sumI_delta,Nat.mul_one] at c
  rw [swap (fun i j => subtotal (M j) (seen M j i))] at c
  have m : sumI (fun i => census 1 1 (M i)) = subtotal K (emptyAt L) := by
    rw [←census_sumI 1 1 M]; simp only [r.mark,subtotal]
  have a (i) : sumI (fun j => subtotal (M i) (seen M i j)) = subtotal (M i) (breadth M i) := by
    unfold subtotal breadth
    rw [←census_sumI 1 1 (fun j x => M i x * seen M i j x)]
    simp only [sumI_mul]
  have b (i) : sumI (fun j => census 1 1 (fun x => allAt i (M i) x * allAt j (M j) x)) =
      census 1 1 (fun x => degree M x * allAt i (M i) x) := by
    rw [←census_sumI 1 1 (fun j x => allAt i (M i) x * allAt j (M j) x)]
    simp only [sumI_mul,degree]
    exact congrArg (census 1 1) (funext fun _ => Nat.mul_comm _ _)
  simp only [m,a,b] at c
  rw [←census_sumI 1 1 (fun i x => degree M x * allAt i (M i) x)] at c
  simp only [sumI_mul] at c
  rw [Nat.two_mul]
  exact c

theorem pressure (h : Double L) (r : Runs L K M) :
    10 * subtotal K (emptyAt L) ≤
      sumI (fun i => subtotal (M i) (breadth M i)) + 6 * subtotal K (occupied L) := by
  have one (x) : 7 * degree M x ≤ degree M x * degree M x +
      12 * (K x * occupied L x) + 6 * (K x * emptyAt L x) := by
    by_cases z : count L x = 0
    · simp only [occupied,emptyAt,z,ite_true,r.hole h x z]
      rcases (show K x=0 ∨ K x=1 by have := r.binary x; omega) with a|a <;> simp [a]
    by_cases k : K x = 0
    · simp [r.off x k]
    have e : K x = 1 := by have := r.binary x; omega
    have p := debit 3 (degree M x)
    simp [occupied,emptyAt,z,e]
    omega
  have t := census_mono 1 1 one
  rw [census_mul,r.balance,census_add,census_add,census_mul,census_mul] at t
  have u := breadth_upper h r
  unfold subtotal at *
  omega

theorem meeting {x : Window d} (p : seen M i j x ≠ 0) :
    ∃ u, allAt j (M j) (put x i u) ≠ 0 := by
  apply Classical.byContradiction; intro no
  have z (u) : allAt j (M j) (put x i u) = 0 := Classical.byContradiction fun h => no ⟨u,h⟩
  unfold seen flag at p
  rw [allAt] at p
  simp [sum4,sum3,z] at p

theorem seen_le (r : Runs L K M) {x : Window d} (m : M i x ≠ 0) (j) :
    seen M i j x ≤ component L i j := by
  by_cases p : seen M i j x = 0
  · omega
  obtain ⟨u,hu⟩ := meeting p
  have e := linked (keep (r.stays i x m).1 u) (r.line j _ hu).1
  simp only [component,e.1,e.2,and_self,ite_true,seen,flag]
  split <;> omega

theorem many_rich (h : Double L) (w : Five L) (r : Runs L K M) :
    6 * subtotal K (emptyAt L) ≤
      sumI (fun i => census 1 1 (rich M i)) + 6 * subtotal K (occupied L) := by
  have f (i) (x) : M i x * breadth M i x ≤ 4*M i x + rich M i x := by
    by_cases m : M i x = 0
    · simp [m]
    have v : breadth M i x ≤ 5 := Nat.le_trans (sumI_mono (seen_le r m)) (w i)
    unfold rich; split
    · rw [show breadth M i x = 5 by omega]; omega
    have := Nat.mul_le_mul_left (M i x) (show breadth M i x ≤ 4 by omega)
    omega
  have c := sumI_mono fun i => census_mono 1 1 (f i)
  simp only [census_add,census_mul,sumI_add,sumI_mul] at c
  have eq : sumI (fun i => census 1 1 (M i)) = subtotal K (emptyAt L) := by
    rw [←census_sumI 1 1 M]; simp only [r.mark,subtotal]
  change sumI (fun i => subtotal (M i) (breadth M i)) ≤
    4 * sumI (fun i => census 1 1 (M i)) + sumI (fun i => census 1 1 (rich M i)) at c
  rw [eq] at c
  have := pressure h r
  omega

theorem rich_all (w : Five L) (r : Runs L K M) {x : Window d} (p : rich M i x ≠ 0)
    (j : Fin d) (miss : seen M i j x = 0) : component L i j = 0 := by
  unfold rich at p
  split at p
  · rename_i bound
    apply Classical.byContradiction
    intro non
    have f (k) : seen M i k x + (if k=j then 1 else 0) ≤ component L i k := by
      by_cases e : k=j
      · subst k; rw [miss,ite_eq_left rfl]; omega
      simpa [e] using seen_le r p k
    have a := sumI_mono f
    rw [sumI_add,sumI_delta] at a
    unfold breadth at bound
    have := w i
    omega
  contradiction

end Ternary.Active.Refine.Foot
