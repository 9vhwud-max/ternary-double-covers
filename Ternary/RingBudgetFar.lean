import Ternary.RingBudgetHits

/-! Sharing across all five ordinary changes. -/
namespace Ternary.Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d}


def Far (L : List (Box d)) (x y : Window d) :=
  ∀ i, (Gold L i x → axis x i ≠ none ∧ axis y i ≠ none ∧ axis x i ≠ axis y i) ∧
    (¬Gold L i x → axis y i = axis x i)

def PaidFar (L : List (Box d)) (x : Window d) :=
  ∃ y z, y ≠ z ∧ Far L x y ∧ 4 ≤ count L y ∧ Far L x z ∧ 4 ≤ count L z

theorem gold_mask (cap : sumI (mask L) ≤ 5) (e : 18 < Junction.bill L x) (i : Fin d) :
    Gold L i x ↔ mask L i = 1 := by
  have n : sumI (HubBox.g L x) = 5 := (Junction.large_full e).1
  have le (i) : HubBox.g L x i ≤ mask L i := by
    by_cases b : Gold L i x
    · simp [HubBox.g,b,mask,show ∃ t, 18 < Junction.bill L t ∧ Gold L i t from ⟨x,e,b⟩]
    simp [HubBox.g,b]
  have eq := full_sum le (Nat.le_antisymm (sumI_mono le) (by omega)) i
  rw [←eq];unfold HubBox.g;split <;> simp_all

def slot (a : Nat) (u v : Cut) :=
  if a = 1 then u ≠ none ∧ v ≠ none ∧ u ≠ v else v = u

def Shell (M : Fin d → Nat) (x y : Window d) :=
  ∀ i, slot (M i) (axis x i) (axis y i)

noncomputable def shell (M : Fin d → Nat) (y x : Window d) :=
  if Shell M x y then 1 else 0

theorem in_shell (cap : sumI (mask L) ≤ 5) (e : 18 < Junction.bill L x) (y : Window d) :
    Far L x y ↔ Shell (mask L) x y := by
  apply forall_congr';intro i
  rw [gold_mask cap e];unfold slot
  split <;> simp_all

private theorem card_line (n : Nat) (v : Cut) :
    sum4 (fun u => if slot n u v then 1 else 0) ≤ 2^n := by
  by_cases p : n = 1
  · rw [p];simp only [slot,ite_true]
    cases v with
    | none => decide
    | some k => revert k;decide
  have eq : sum4 (fun u => if slot n u v then 1 else 0) = 1 := by
    simp only [slot,p,ite_false]
    cases v with
    | none => decide
    | some k => revert k; decide
  rw [eq]; exact Nat.two_pow_pos _

theorem card_shell (M : Fin d → Nat) (y : Window d) :
    census 1 1 (shell M y) ≤ 2^sumI M := by
  induction d with
  | zero => simp [census,shell,Shell,sumI]
  | succ n ih =>
    let N := fun i : Fin n => M i.succ
    let F := fun u : Cut => if slot (M 0) u y.1 then 1 else 0
    have eq (u : Cut) (t : Window n) :
        shell M y (u,t) = F u * shell N y.2 t := by
      have e : Shell M (u,t) y ↔ slot (M 0) u y.1 ∧ Shell N t y.2 := by
        constructor
        · intro a;exact ⟨a 0,fun i => a i.succ⟩
        rintro ⟨a,b⟩ k; cases k using Fin.cases with
        | zero => exact a
        | succ i => exact b i
      unfold shell F; rw [e];split <;> (repeat' split) <;> grind
    rw [census,sumI,Nat.pow_add]
    apply Nat.le_trans _ (Nat.mul_le_mul (card_line (M 0) y.1) (ih N y.2))
    rw [←census_mul]
    apply census_mono;intro t
    simp only [eq,Nat.one_mul,sum4,sum3,Nat.add_mul,F,Nat.le_refl]

private theorem in_shell_of {M : Fin d → Nat}
    (acc : ∀ i, Gold L i x ↔ M i = 1) (y : Window d) :
    Far L x y ↔ Shell M x y := by
  apply forall_congr';intro i
  rw [acc];unfold slot
  split <;> simp_all

private theorem other (u v : Cut) : ∃ k : Fin 3, u ≠ some k ∧ some k ≠ v := by
  cases u <;> cases v
  · decide
  · rename_i t;revert t;decide
  · rename_i t;revert t;decide
  rename_i t q;revert t q;decide

private theorem edge (h : Double L) (w : Five L) {M : Fin d → Nat} (acc : ∀ i, Gold L i x ↔ M i = 1)
    (e : 21 < Junction.bill L x) {y : Window d} (f : Far L x y) (i : Fin d) :
    4 * HubBox.g L x i ≤ source L i x *
      allAt i (fun p => arm L p * shell M y p) x := by
  by_cases a : Gold L i x
  case neg => simp [HubBox.g,a]
  have r : 18 < Junction.bill L x := by omega
  obtain ⟨k,u,v⟩ := other (axis x i) (axis y i)
  have ne : put x i (some k) ≠ x := by
    intro t; apply u; rw [←t,axis_put_self]
  have m := ord_arm h w r a k ne
  have q : shell M y (put x i (some k)) = 1 := by
    apply ite_eq_left; intro j
    by_cases b : i=j
    · subst j; rw [axis_put_self]
      have z := (f i).1 a
      simp [slot,(acc i).mp a,z.2.1,v]
    rw [axis_put_other _ _ _ _ b]
    exact (in_shell_of acc y).mp f j
  simp only [HubBox.g,a,ite_true,source,wt,e]
  have ge (f : Window d → Nat) : f (put x i (some k)) ≤ allAt i f x := by
    rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;>
      simp only [allAt,sum4,sum3] <;> omega
  apply Nat.mul_le_mul_left
  apply Nat.le_trans _ (ge _)
  rw [m,q,Nat.mul_one];exact Nat.le_refl _

noncomputable def winners (L : List (Box d)) (y x : Window d) :=
  if 21 < Junction.bill L x ∧ Far L x y then 1 else 0

theorem single_bound (h : Double L) (w : Five L) {M : Fin d → Nat}
    (cap : sumI M ≤ 5) (y : Window d) (P : Window d → Prop) [DecidablePred P]
    (acc : ∀ x, P x → 21 < Junction.bill L x ∧ Far L x y ∧ ∀ i, Gold L i x ↔ M i = 1) :
    census 1 1 (fun x => if P x then 1 else 0) ≤ 12 := by
  let s := shell M y
  let f (p : Window d) := arm L p * s p
  have give (x : Window d) : 20 * (if P x then 1 else 0) ≤
      sumI (fun i => source L i x * allAt i f x) := by
    split
    · rename_i hx
      obtain ⟨b,g,a⟩ := acc x hx
      have v := sumI_mono (edge h w a b g)
      have n : sumI (HubBox.g L x) = 5 :=
        (Junction.large_full (by omega : 18 < Junction.bill L x)).1
      rw [sumI_mul,n] at v;exact v
    simp
  have transfer :
      census 1 1 (fun x => sumI (fun i => source L i x * allAt i f x)) =
        census 1 1 (fun p => s p * traffic L p) := by
    have eq (p : Window d) :
        s p * traffic L p = sumI fun i => f p * allAt i (source L i) p := by
      unfold traffic f;rw [sumI_mul,←Nat.mul_assoc,Nat.mul_comm (s p)]
    simp only [eq,census_sumI]
    apply congrArg sumI;funext i;exact sum_rows i _ _
  have room (p : Window d) : s p * traffic L p + 12 * (if P p then 1 else 0) ≤ 12 * s p := by
    split
    · rename_i hp
      obtain ⟨b,g,a⟩ := acc p hp
      have e : 18 < Junction.bill L p := by omega
      have t := five w (Junction.large_full e).1
      have q : s p = 1 := ite_eq_left ((in_shell_of a y).mp g)
      simp [q,traffic,arm,t]
    rw [Nat.mul_zero,Nat.add_zero,Nat.mul_comm 12];exact Nat.mul_le_mul_left _ (arm_cap h w p)
  have a := census_mono 1 1 give
  rw [census_mul,transfer] at a
  have b := census_mono 1 1 room
  rw [census_add,census_mul,census_mul] at b
  have c : census 1 1 s ≤ 32 := Nat.le_trans (card_shell _ _) (Nat.pow_le_pow_right (by decide) cap)
  omega

theorem far_bound (h : Double L) (w : Five L) (cap : sumI (mask L) ≤ 5) (y : Window d) :
    census 1 1 (fun x => if 21 < Junction.bill L x ∧ Far L x y then 1 else 0) ≤ 12 := by
  apply single_bound h w cap y (fun x => 21 < Junction.bill L x ∧ Far L x y)
  rintro x ⟨e,p⟩
  exact ⟨e,p,gold_mask cap (by omega : 18 < Junction.bill L x)⟩
end Ternary.Active.Refine.Foot.Offset.Front.Purse
