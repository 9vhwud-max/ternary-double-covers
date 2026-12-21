import Ternary.FoldPayLoad

/-! Competition between four- and five-change receipts in the same binary shell. -/
namespace Ternary.Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x y z u : Window d}
  {b c : Box d}


private theorem freq (a b : Cut) (F : Cut → Nat)
    (h : ∀ k : Fin 3, a ≠ some k → b ≠ some k → F (some k) = 1) :
    1 ≤ sum4 F ∧ (a = b → 2 ≤ sum4 F) := by
  have l := h 0;have m := h 1;have r := h 2
  simp only [sum4,sum3]
  constructor
  · by_cases eq : a=some 0
    · by_cases eb : b=some 1
      · subst a;subst b;simp at r;omega
      subst a;simp [eb] at m;omega
    by_cases eb : b=some 0
    · subst b;by_cases e : a=some 1
      · subst a;simp at r;omega
      simp [e] at m;omega
    have := l eq eb;omega
  intro e;subst b
  by_cases e : a=some 0
  · subst a;simp at m r;omega
  have := l e e
  by_cases e : a=some 1
  · subst a;simp at r;omega
  have := m e e;omega

private theorem gold_fixed_set {M : Fin d → Nat} (cap : HubBox.g L x = M) (i : Fin d) :
    Gold L i x ↔ M i = 1 := by
  rw [←cap];by_cases b : Gold L i x <;> simp [HubBox.g,b]

private theorem route (h : Double L) (w : Five L) {M : Fin d → Nat} (cap : HubBox.g L x = M)
    (r : RegularPeak L x) (g : Gold L i x) (y : Window d) (target : axis y i ≠ none)
    (acc : ∀ j, i ≠ j → slot (M j) (axis x j) (axis y j)) :
    let n := origin L i x * allAt i (fun p => arm L p * shell M y p) x
    1 ≤ n ∧ (axis x i = axis y i → 2 ≤ n) := by
  have e : 18 < Junction.bill L x := by have := reg_high r;omega
  simp only [origin,ite_eq_left (show RegularPeak L x ∧ Gold L i x from ⟨r,g⟩),Nat.one_mul,allAt]
  apply freq;intro k a b
  have ne : put x i (some k) ≠ x := by intro t;apply a;rw [←t,axis_put_self]
  have q : shell M y (put x i (some k)) = 1 := by
    apply ite_eq_left; intro j
    by_cases ij : i=j
    · subst j;rw [axis_put_self]
      have n : axis y i ≠ none := by
        -- Only ordinary targets have been requested.
        exact target
      simp [slot,(gold_fixed_set cap i).mp g,n,Ne.symm b]
    rw [axis_put_other _ _ _ _ ij];exact acc j ij
  rw [q,ord_arm h w e g k ne,Nat.mul_one]

private theorem transfer (h : Double L) (w : Five L) {M : Fin d → Nat}
    (x y : Window d) (cap : HubBox.g L x = M) :
    2*fourth L y x + 5*fifth L y x ≤
      sumI (fun i => origin L i x * allAt i (fun p => arm L p * shell M y p) x) := by
  by_cases a : RegularPeak L x
  case neg => simp [fourth,fifth,a]
  have e : 18 < Junction.bill L x := by have := reg_high a;omega
  by_cases b : Far L x y
  · have no : ¬ Quad L x y := by
      rintro ⟨i,g,t⟩
      exact ((b i).1 g).2.2 ((t i).2 (by simp)).symm
    simp only [fourth,fifth,no,b,a,and_self,and_false,ite_false,ite_true,
      Nat.mul_zero,Nat.zero_add,Nat.mul_one]
    have t : Shell M x y := by
      intro i
      unfold slot;simp only [←gold_fixed_set cap i];split
      · exact (b i).1 (by assumption)
      exact (b i).2 (by assumption)
    have f : sumI (HubBox.g L x) = 5 := (Junction.large_full e).1
    rw [←f];apply sumI_mono;intro i
    by_cases g : Gold L i x
    · rw [HubBox.g,ite_eq_left g]
      exact (route h w cap a g y ((b i).1 g).2.1 (fun j _ => t j)).1
    simp [HubBox.g,g]
  by_cases c : Quad L x y
  case neg => simp [fourth,fifth,b,c]
  simp [fourth,fifth,b,c,a]
  obtain ⟨i,g,t⟩ := c
  have u : axis y i = axis x i := (t i).2 (by simp)
  have n : axis y i ≠ none := by
    intro l
    have k := (step_gold g).2
    rw [←l,u,put_back] at k
    have := (Junction.branches (by omega : Junction.bill L x ≠ 0)).1.1;omega
  apply Nat.le_trans _ (sumI_ge _ i)
  refine (route h w cap a g y n ?_).2 u.symm
  intro j ij
  by_cases p : Gold L j x
  · rw [slot,ite_eq_left ((gold_fixed_set cap j).mp p)]
    exact (t _).1 ⟨p,ij.symm⟩
  have q := mt (gold_fixed_set cap j).mpr p
  rw [slot,ite_eq_right q];exact (t _).2 (by simp [p])

private noncomputable def bundle (L : List (Box d)) (y x : Window d) :=
  2 * fourth L y x + 7 * fifth L y x

private theorem union_cell (h : Double L) (w : Five L) (y : Window d)
    (P : Window d → Prop) [DecidablePred P] (M : Fin d → Nat)
    (size : sumI M = 5) (cap : ∀ x, P x → HubBox.g L x = M) :
    census 1 1 (fun x => if P x then bundle L y x else 0) ≤ 64 := by
  let s := shell M y
  let f (p : Window d) := arm L p * s p
  have rev :
      census 1 1 (fun x => sumI (fun i => origin L i x * allAt i f x)) =
        census 1 1 (fun p => s p * fanout L p) := by
    have eq (p : Window d) :
        s p * fanout L p = sumI fun i => f p * allAt i (origin L i) p := by
      unfold fanout f;rw [sumI_mul,←Nat.mul_assoc,Nat.mul_comm (s p)]
    simp only [eq,census_sumI]
    apply congrArg sumI;funext i;exact sum_rows i _ _
  have room (p : Window d) : s p * fanout L p + (if P p then 2 * fifth L y p else 0) ≤ 2 * s p := by
    by_cases pp : P p
    case neg =>
      rw [ite_eq_right pp,Nat.add_zero,Nat.mul_comm 2];exact Nat.mul_le_mul_left _ (cap_arm w p)
    rw [ite_eq_left pp]
    unfold fifth;split
    · rename_i hp
      obtain ⟨a,b⟩ := hp
      have e : 18 < Junction.bill L p := by have := reg_high a;omega
      have t := five w (Junction.large_full e).1
      have q : s p = 1 := by
        apply ite_eq_left;intro i
        unfold slot;simp only [←gold_fixed_set (cap _ pp) i];split
        · exact (b i).1 (by assumption)
        exact (b i).2 (by assumption)
      simp [q,fanout,arm,t]
    rw [Nat.mul_zero,Nat.add_zero,Nat.mul_comm 2];exact Nat.mul_le_mul_left _ (cap_arm w p)
  have give (x) : (if P x then 2*fourth L y x + 5*fifth L y x else 0) ≤
      sumI (fun i => origin L i x * allAt i f x) := by
    split
    · exact transfer h w x y (cap _ (by assumption))
    exact Nat.zero_le _
  have eq (x) : (if P x then bundle L y x else 0) =
      (if P x then 2*fourth L y x + 5*fifth L y x else 0) +
      (if P x then 2 * fifth L y x else 0) := by
    unfold bundle;split <;> omega
  have a := census_mono 1 1 give
  rw [rev] at a
  have b := census_mono 1 1 room
  rw [census_add,census_mul] at b
  have c : census 1 1 s ≤ 32 := Nat.le_trans (card_shell _ _) (Nat.pow_le_pow_right (by decide) (Nat.le_of_eq size))
  rw [funext eq,census_add];omega



private theorem join_cells (h : Double L) (w : Five L) (y : Window d) (n : Nat)
    (P : Window d → Prop) [DecidablePred P] (M : Fin d → Nat)
    (size : sumI M = n) (sites : ∀ x, P x → RegularPeak L x)
    (axes : ∀ x, P x → ∀ i, HubBox.g L x i ≤ M i) :
    census 1 1 (fun x => if P x then bundle L y x else 0) ≤ 64 * (n / 5) := by
  induction n using Nat.strongRecOn generalizing P M with
  | ind n ih =>
    by_cases yes : ∃ u, P u
    case neg =>
      have z (x) : ¬P x := fun px => yes ⟨x,px⟩
      simp [z,census_const]
    obtain ⟨u,pu⟩ := yes
    have e := reg_high (sites u pu)
    let K := HubBox.g L u
    let Q := fun x => P x ∧ HubBox.g L x = K
    let R := fun x => P x ∧ HubBox.g L x ≠ K
    have a : sumI K = 5 := (Junction.large_full (by omega : 18 < Junction.bill L u)).1
    have one : census 1 1 (fun x => if Q x then bundle L y x else 0) ≤ 64 := by
      exact union_cell h w y Q K a (fun _ p => p.2)
    let N := fun i => M i - K i
    have l : sumI N + 5 = n := by
      rw [←a,←sumI_add,←size]
      apply congrArg sumI;funext i;exact Nat.sub_add_cancel (axes _ pu i)
    have le (x) (p : R x) (i) : HubBox.g L x i ≤ N i := by
      by_cases g : Gold L i x
      · have v : ¬Gold L i u := fun t => p.2
          ((block_gold w (reg_high (sites _ p.1)) g).trans (block_gold w e t).symm)
        have := axes x p.1 i
        simpa [N,K,HubBox.g,v] using this
      simp [HubBox.g,g]
    have rest := ih (sumI N) (by omega) R N rfl (fun x p => sites x p.1) le
    have b (x) : (if P x then bundle L y x else 0) ≤
        (if Q x then bundle L y x else 0) + (if R x then bundle L y x else 0) := by
      by_cases s : HubBox.g L x = K <;> simp [Q,R,s]
    have both := census_mono 1 1 b
    rw [census_add] at both
    rw [show n/5 = 1 + sumI N/5 by omega,Nat.mul_add,Nat.mul_one]
    omega




theorem union_all (h : Double L) (w : Five L) (y : Window d) :
    2*buyers4 L y + 7*buyers5 L y ≤ 64*(sumI (mask L) / 5) := by
  have eq (x) : (if RegularPeak L x then bundle L y x else 0) =
      2*fourth L y x + 7*fifth L y x := by
    by_cases q : RegularPeak L x <;> simp [q,bundle,fourth,fifth]
  have ge (x) (p : RegularPeak L x) (i) : HubBox.g L x i ≤ mask L i := by
    by_cases b : Gold L i x
    · have e : 18 < Junction.bill L x := by have := reg_high p;omega
      have t : mask L i = 1 := ite_eq_left ⟨x,e,b⟩
      simp [HubBox.g,b,t]
    simp [HubBox.g,b]
  have a := join_cells h w y _ (RegularPeak L) (mask L) rfl (fun _ p => p) ge
  rw [funext eq,census_add,census_mul,census_mul] at a;exact a

theorem union45 (h : Double L) (w : Five L) (cap : sumI (mask L) ≤ 5) (y : Window d) :
    2*buyers4 L y + 7*buyers5 L y ≤ 64 := by
  have := union_all h w y;omega


end Ternary.Active.Refine.Foot.Offset.Front.Purse
