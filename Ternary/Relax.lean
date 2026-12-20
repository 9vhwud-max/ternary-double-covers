import Ternary.RelaxRows

/-! Several active axes pay for each other even with cross-arrows.
No conditions on block size or independence are used in this step. -/
namespace Ternary.Active.Refine.Cascade.Relax
open Lower Chart
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {A B : Fin d → Prop} {x : Window d}

noncomputable def lone (L : List (Box d)) (x : Window d) :=
  if Two L x then 0 else emptyAt L x

noncomputable def diverse (L : List (Box d)) (x : Window d) :=
  if Different L x then emptyAt L x else 0

theorem two_of (a : Different L x) : Two L x := by
  obtain ⟨i,j,p,q,e⟩ := a
  exact ⟨i,j,p,q,fun b => e (congrArg (rank L) b)⟩

theorem volume (L : List (Box d)) (K : Window d → Nat) :
    census 1 1 K = subtotal K (emptyAt L) + subtotal K (occupied L) := by
  unfold subtotal; rw [←census_add]
  apply congrArg (census 1 1)
  funext x; unfold emptyAt occupied; split <;> simp

theorem mass (cov : Double L) (K : Window d → Nat) :
    2 * subtotal K (occupied L) + 2 * subtotal K (Outer.high L) ≤ subtotal K (count L) := by
  unfold subtotal; rw [←census_mul,←census_mul,←census_add]
  apply census_mono
  intro x
  rw [Nat.mul_left_comm 2,Nat.mul_left_comm 2 (K x) (Outer.high L x),←Nat.mul_add]
  apply Nat.mul_le_mul_left
  have e : count L x % 4 + 2 * carry L x = 2 := carry_formula cov _
  unfold Outer.high occupied; split <;> split <;> omega

theorem burden (cov : Double L) (w : Five L) (s : Through L K) :
    36 * census 1 1 K + 2 * subtotal K (diverse L) + 66 * subtotal K (Outer.high L) ≤
      33 * subtotal K (count L) + 18 * subtotal K (lone L) := by
  have t (x) : K x * (emptyAt L x * demand L x) + 18 * (K x * lone L x) =
      36 * (K x * emptyAt L x) + 2 * (K x * diverse L x) := by
    by_cases a : Different L x
    · simp [diverse,lone,demand,a,two_of a]; grind
    by_cases b : Two L x <;> simp [diverse,lone,demand,a,b] <;> grind
  have e := congrArg (census 1 1) (funext t)
  rw [census_add,census_add,census_mul,census_mul,census_mul] at e
  have b := weighted cov w s
  have m := mass cov K
  have v := volume L K
  simp only [subtotal] at *; omega

theorem joint (cov : Double L) (w : Five L) (s : Through L K)
    (two : ∀ x, K x ≠ 0 → count L x = 0 → Two L x) :
    12 * census 1 1 K + 22 * subtotal K (Outer.high L) ≤ 11 * subtotal K (count L) := by
  have no (x) : K x * lone L x = 0 := by
    by_cases p : K x = 0
    · simp [p]
    by_cases q : count L x = 0
    · simp [lone,two x p q]
    simp [lone,emptyAt,q]
  have b := burden cov w s
  have t : subtotal K (lone L) = 0 := by
    rw [subtotal,funext no,census_const,Nat.zero_mul]
  omega

theorem joint_rank (cov : Double L) (w : Five L) (s : Through L K)
    (diff : ∀ x, K x ≠ 0 → count L x = 0 → Different L x) :
    19 * census 1 1 K + 34 * subtotal K (Outer.high L) ≤ 17 * subtotal K (count L) := by
  have eq (x) : K x * (emptyAt L x * demand L x) = 38 * (K x * emptyAt L x) := by
    by_cases p : K x = 0
    · simp [p]
    by_cases q : count L x = 0
    · simp [demand,diff x p q,emptyAt,q,Nat.mul_comm]
    simp [emptyAt,q]
  have b := weighted cov w s
  have h : subtotal K (fun x => emptyAt L x * demand L x) = 38 * subtotal K (emptyAt L) := by
    rw [subtotal,funext eq,census_mul]; rfl
  have m := mass cov K
  have v := volume L K; omega

/-- No arrow restrictions. The sides need only have distinct active
witnesses at holes, and need not be unions of components. -/
theorem cut (cov : Double L) (w : Five L) (s : Through L K)
    (disjoint : ∀ i, A i → ¬B i)
    (a : ∀ x, K x ≠ 0 → count L x = 0 → active L A x = 1)
    (b : ∀ x, K x ≠ 0 → count L x = 0 → active L B x = 1) :
    12 * census 1 1 K ≤ 11 * subtotal K (count L) := by
  have two (x) (p : K x ≠ 0) (z : count L x = 0) : Two L x := by
    have u := a x p z; have v := b x p z
    unfold active at u v
    split at u
    · rename_i l
      split at v
      · rename_i m
        obtain ⟨i,ai,oi⟩ := l
        obtain ⟨j,bj,oj⟩ := m
        exact ⟨i,j,oi,oj,fun e => disjoint j (e ▸ ai) bj⟩
      contradiction
    contradiction
  have := joint cov w s two; omega

theorem necessary (cov : Double L) (w : Five L) (sm : L.length ≤ 2^d) :
    3 * 4^d + 2*census 1 1 (diverse L) + 66*census 1 1 (Outer.high L) +
      33*(2^d * (2^d-L.length)) ≤ 18*census 1 1 (lone L) := by
  have e := burden cov w (K:=fun _ => 1) (fun _ _ _ _ _ => rfl)
  simp only [subtotal,Nat.one_mul,census_const] at e
  change 36*4^d + 2*census 1 1 (diverse L) + 66*census 1 1 (Outer.high L) ≤
    33*census 1 1 (count L) + 18*census 1 1 (lone L) at e
  rw [census_count] at e
  have := Nat.mul_le_mul_left (2^d) sm
  rw [Nat.mul_sub,←Nat.mul_pow,show 2*2=4 by decide]
  rw [←Nat.mul_pow] at this
  change 2^d * L.length ≤ 4^d at this
  omega

end Ternary.Active.Refine.Cascade.Relax
