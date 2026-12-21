import Ternary.FoldPayCube

/-! Total reverse load for four and five changes, across all components. -/
namespace Ternary.Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x y z u : Window d}
  {b c : Box d}


theorem quad_block (h : Double L) (w : Five L) (y : Window d) (P : Window d → Prop)
    [DecidablePred P] (m : ∀ x, P x → RegularPeak L x ∧ Quad L x y)
    (M : Fin d → Nat) (bits : ∀ i, M i ≤ 1) (size : sumI M = 5)
    (eq : ∀ x, P x → HubBox.g L x = M) :
    census 1 1 (fun x => if P x then 1 else 0) ≤ 20 := by
  let Q (i : Fin d) (x : Window d) := P x ∧ M i = 1 ∧ Shell (dropAxis M i) x y
  have ck (i) (x) (p : Q i x) : Cluster L y x := by
    refine ⟨(m _ p.1).1,?_⟩;intro j ne
    have g := p.2.2 j
    unfold slot at g
    split at g
    · rename_i z
      unfold dropAxis at z
      rw [←eq x p.1] at z
      unfold HubBox.g at z
      exact ⟨by grind,g.1,g.2.1⟩
    exact False.elim (ne g.symm)
  have one (i) : census 1 1 (fun x => if Q i x then 1 else 0) ≤ 4 * M i := by
    by_cases b : M i = 1
    · refine Nat.le_trans ?_ (show 4 ≤ 4 * M i by simp [b])
      refine regular_cube h w y (Q i) (ck i) (dropAxis M i) ?_ (fun _ t => t.2.2) 1
        (by have := dropped b;omega)
      intro t;unfold dropAxis;split <;> simp [bits]
    simp [Q,b,census_const]
  have cover (x) : (if P x then 1 else 0) ≤ sumI (fun i => if Q i x then 1 else 0) := by
    split
    · rename_i p
      obtain ⟨i,g,a⟩ := (m x p).2
      have b : Q i x := by
        refine ⟨p,by rw [←eq _ p];simp [HubBox.g,g],?_⟩;intro j
        have c : dropAxis M i j = 1 ↔ Gold L j x ∧ j ≠ i := by
          rw [←eq x p];unfold dropAxis HubBox.g;grind
        unfold slot;simp only [c];split
        · exact (a j).1 (by assumption)
        exact (a j).2 (by assumption)
      apply Nat.le_trans _ (sumI_ge _ i);simp [b]
    omega
  have c := census_mono 1 1 cover
  have u := sumI_mono one
  rw [census_sumI] at c;rw [sumI_mul,size] at u;omega

theorem far_block (h : Double L) (w : Five L) (y : Window d) (P : Window d → Prop)
    [DecidablePred P] (m : ∀ x, P x → RegularPeak L x ∧ Far L x y)
    (M : Fin d → Nat) (bits : ∀ i, M i ≤ 1) (size : sumI M = 5)
    (eq : ∀ x, P x → HubBox.g L x = M) :
    census 1 1 (fun x => if P x then 1 else 0) ≤ 8 := by
  refine regular_cube h w y P ?_ M bits ?_ 2 size
  · intro x p
    obtain ⟨r,a⟩ := m x p
    refine ⟨r,?_⟩;intro i n
    have g : Gold L i x := Classical.byContradiction fun no => n ((a i).2 no).symm
    exact ⟨g,((a i).1 g).1,((a i).1 g).2.1⟩
  intro x p i
  have a := (m x p).2 i
  rw [←eq _ p]
  by_cases g : Gold L i x
  · simpa [slot,HubBox.g,g] using a.1 g
  simpa [slot,HubBox.g,g] using a.2 g

theorem block_gold (w : Five L) (e : 21 < Junction.bill L x) (g : Gold L i x) :
    HubBox.g L x = component L i := by
  have le (j) : HubBox.g L x j ≤ component L i j := by
    by_cases q : Gold L j x
    · simp [HubBox.g,q,component,linked (step_gold g).1 (step_gold q).1]
    simp [HubBox.g,q]
  have a : sumI (HubBox.g L x) = 5 :=
    (Junction.large_full (by omega : 18 < Junction.bill L x)).1
  exact funext (full_sum le (Nat.le_antisymm (sumI_mono le) (by have := w i;omega)))


private theorem split_caps (w : Five L) (n B : Nat)
    (T P : Window d → Prop) [DecidablePred P] (M : Fin d → Nat)
    (size : sumI M = n) (sites : ∀ x, P x → T x)
    (cost : ∀ x, T x → 21 < Junction.bill L x)
    (localcap : ∀ (Q : Window d → Prop) [DecidablePred Q], (∀ x, Q x → T x) →
      ∀ A : Fin d → Nat, (∀ i, A i ≤ 1) → sumI A = 5 → (∀ x, Q x → HubBox.g L x = A) →
      census 1 1 (fun x => if Q x then 1 else 0) ≤ B)
    (axes : ∀ x, P x → ∀ i, HubBox.g L x i ≤ M i) :
    census 1 1 (fun x => if P x then 1 else 0) ≤ B * (n / 5) := by
  induction n using Nat.strongRecOn generalizing P M with
  | ind n ih =>
    by_cases yes : ∃ u, P u
    case neg =>
      have z (x) : ¬P x := fun px => yes ⟨x,px⟩
      simp [z,census_const]
    obtain ⟨u,pu⟩ := yes
    have e := cost u (sites u pu)
    let K := HubBox.g L u
    let Q := fun x => P x ∧ HubBox.g L x = K
    let R := fun x => P x ∧ HubBox.g L x ≠ K
    have a : sumI K = 5 := (Junction.large_full (by omega : 18 < Junction.bill L u)).1
    have one : census 1 1 (fun x => if Q x then 1 else 0) ≤ B := by
      refine localcap Q (fun _ p => sites _ p.1) K ?_ a (fun _ p => p.2)
      intro i;unfold K HubBox.g;split <;> omega
    let N := fun i => M i - K i
    have l : sumI N + 5 = n := by
      rw [←a,←sumI_add,←size]
      apply congrArg sumI;funext i;exact Nat.sub_add_cancel (axes _ pu i)
    have le (x) (p : R x) (i) : HubBox.g L x i ≤ N i := by
      by_cases g : Gold L i x
      · have v : ¬Gold L i u := fun t => p.2
          ((block_gold w (cost _ (sites _ p.1)) g).trans (block_gold w e t).symm)
        have := axes x p.1 i
        simpa [N,K,HubBox.g,v] using this
      simp [HubBox.g,g]
    have rest := ih (sumI N) (by omega) R N rfl (fun x p => sites x p.1) le
    have b (x) : (if P x then 1 else 0) ≤
        (if Q x then 1 else 0) + (if R x then 1 else 0) := by
      by_cases s : HubBox.g L x = K <;> simp [Q,R,s]
    have both := census_mono 1 1 b
    rw [census_add] at both
    rw [show n/5 = 1 + sumI N/5 by omega,Nat.mul_add,Nat.mul_one]
    omega



noncomputable def buyers4 (L : List (Box d)) (y : Window d) := census 1 1 (fourth L y)
noncomputable def buyers5 (L : List (Box d)) (y : Window d) := census 1 1 (fifth L y)

theorem cap_four (h : Double L) (w : Five L) (y : Window d) :
    buyers4 L y ≤ 20 * (sumI (mask L) / 5) := by
  apply split_caps w _ 20 (fun x => RegularPeak L x ∧ Quad L x y)
    (fun x => RegularPeak L x ∧ Quad L x y) (mask L) rfl (fun _ p => p)
    (fun _ p => reg_high p.1) (quad_block h w y)
  intro x p i
  by_cases b : Gold L i x
  · have e : 18 < Junction.bill L x := by have := reg_high p.1;omega
    have t : mask L i = 1 := ite_eq_left ⟨x,e,b⟩
    simp [HubBox.g,b,t]
  simp [HubBox.g,b]

theorem cap_five (h : Double L) (w : Five L) (y : Window d) :
    buyers5 L y ≤ 8 * (sumI (mask L) / 5) := by
  apply split_caps w _ 8 (fun x => RegularPeak L x ∧ Far L x y)
    (fun x => RegularPeak L x ∧ Far L x y) (mask L) rfl (fun _ p => p)
    (fun _ p => reg_high p.1) (far_block h w y)
  intro x p i
  by_cases b : Gold L i x
  · have e : 18 < Junction.bill L x := by have := reg_high p.1;omega
    have t : mask L i = 1 := ite_eq_left ⟨x,e,b⟩
    simp [HubBox.g,b,t]
  simp [HubBox.g,b]


end Ternary.Active.Refine.Foot.Offset.Front.Purse
