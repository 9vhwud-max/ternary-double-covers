import Ternary.JunctionBill

namespace Ternary.Active.Refine.Foot.Offset.Front.Junction
open Chart Lower Corner Cascade RG SupportCode OuterPay
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d}
  {K : Window d → Nat}

noncomputable def rigid (L : List (Box d)) (x : Window d) :=
  sumI fun i => if Gold L i x ∧ ¬Bridge L i x then 1 else 0

noncomputable def ties (L : List (Box d)) (x : Window d) :=
  sumI fun i => if Bridge L i x ∧ Linked L i x then 1 else 0

/-- Automatic routing: a 245 line can charge a five only if the
other large endpoint was already a four-hub. -/
theorem refunds (h : Hub L x) :
    (crowd L x = 4 → returned L x + 3*rigid L x = 3*rich L x) ∧
    (crowd L x = 5 → returned L x + 6*rigid L x + 3*ties L x = 6*rich L x) := by
  have q := h.1
  unfold returned rigid ties rich
  rw [ite_eq_right (by omega : count L x ≠ 0)]
  constructor
  · intro t
    rw [←sumI_mul,←sumI_mul,←sumI_add]
    apply congrArg sumI;funext i
    have e : Linked L i x := ⟨axis x i,by rw [put_back];exact ⟨h,t⟩⟩
    by_cases b : Bridge L i x
    · simp [discount,b,t,cut,e,b.1,vote,active b.1.1.1]
    simp [discount,b]
  intro t
  rw [←sumI_mul,←sumI_mul,←sumI_mul,←sumI_add,←sumI_add]
  apply congrArg sumI;funext i
  by_cases b : Bridge L i x
  · by_cases e : Linked L i x <;> simp [discount,b,t,cut,e,b.1,vote,active b.1.1.1]
  simp [discount,b]

theorem branches (e : bill L x ≠ 0) :
    Hub L x ∧
    ((crowd L x = 4 ∧ 5 ≤ degree L x + rigid L x ∧ 1 ≤ rigid L x ∧
        bill L x + 12 = 3*(degree L x + rigid L x)) ∨
     (crowd L x = 5 ∧ 17 ≤ 2*degree L x + 6*rigid L x + 3*ties L x ∧
        (2 ≤ rigid L x ∨ 1 ≤ ties L x) ∧
        bill L x + 16 = 2*degree L x + 6*rigid L x + 3*ties L x)) := by
  unfold bill at e ⊢
  have a := (site (by omega : over L x ≠ 0)).1
  have v := limited L x
  obtain ⟨b,c⟩ := refunds a
  refine ⟨a,?_⟩
  unfold over at e ⊢
  rcases a.2.2.2 with h|h
  · left; rw [ite_eq_left a.1,ite_eq_left h.1] at e ⊢;omega
  right
  rw [ite_eq_left a.1,ite_eq_right (by omega : crowd L x ≠ 4),ite_eq_left h.1] at e ⊢
  omega

theorem partner (cl : ClosedOn L K) (k : K x = 1) (e : bill L x ≠ 0)
    (t : crowd L x = 5) (low : rigid L x < 2) :
    ∃ i u, Bridge L i x ∧ Hub L (put x i u) ∧ crowd L (put x i u) = 4 ∧
      K (put x i u) = 1 ∧ put x i u ≠ x := by
  have z : 1 ≤ ties L x := by have := (branches e).2; omega
  obtain ⟨i,b,u,p,q⟩ : ∃ i, Bridge L i x ∧ Linked L i x := by
    apply Classical.byContradiction; intro n
    have f (i) : ¬(Bridge L i x ∧ Linked L i x) := fun h => n ⟨i,h⟩
    simp [ties,f,sumI_zero] at z
  refine ⟨i,u,b,p,q,?_,?_⟩
  · rw [cl _ _ (active b.1.1.1),k]
  intro n;rw [n] at q;omega

noncomputable def charged (L : List (Box d)) (x : Window d) :=
  if bill L x = 0 then 0 else 1

noncomputable def large (L : List (Box d)) (x : Window d) :=
  if 18 < bill L x then 1 else 0

theorem large_full (e : 18 < bill L x) : rich L x = 5 ∧ 4 ≤ rigid L x := by
  have p := (branches (by omega : bill L x ≠ 0))
  have := limited L x
  have := subset L x
  have t : rigid L x + ties L x ≤ rich L x := by
    unfold rigid ties rich; rw [←sumI_add]
    apply sumI_mono; intro i
    split <;> split <;> split <;> try omega
    all_goals grind [Bridge]
  omega

theorem spread (h : Double L) (w : Five L) (m : L.length ≤ 2^d) :
    36*(2^d*(2^d-L.length)) + 28*census 1 1 (free L) + 21*highMass L +
      12*census 1 1 (high L) + census 1 1 (spare L) <
      18*census 1 1 (charged L) + 6*census 1 1 (large L) := by
  have p (x : Window d) : bill L x ≤ 18*charged L x + 6*large L x := by
    unfold charged large bill
    by_cases v : over L x = 0
    · omega
    have := (site v).2;split <;> split <;> omega
  have t := census_mono 1 1 p
  rw [census_add,census_mul,census_mul] at t
  have := global h w
  have := compulsory h
  have g := Nat.mul_le_mul_left (2^d) m
  rw [←Nat.mul_pow,show 2*2=4 by rfl] at g
  rw [Nat.mul_sub,←Nat.mul_pow,show 2*2=4 by rfl]; omega

theorem nine {R : List (Box 9)} (h : Double R) (w : Five R) (m : R.length < 512) :
    3073 + 2*census 1 1 (high R) ≤
      3*census 1 1 (charged R) + census 1 1 (large R) ∧
    (census 1 1 (large R) = 0 → 1025 ≤ census 1 1 (charged R)) := by
  have := spread h w (by omega); omega

end Ternary.Active.Refine.Foot.Offset.Front.Junction
