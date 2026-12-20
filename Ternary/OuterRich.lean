import Ternary.OuterLocal

/-! Counting positions rather than mass leaves all excess multiplicities
available. Eleven holes per heavy position then give a strict margin. -/
namespace Ternary.Active.Refine.Cascade.Outer
open Lower Chart
variable {d : Nat} {L : List (Box d)} {A : Fin d → Prop} {i : Fin d} {x : Window d}

def high (L : List (Box d)) (x : Window d) := if 4 ≤ count L x then 1 else 0

private noncomputable def share (L : List (Box d)) (A : Fin d → Prop)
    (i : Fin d) (x : Window d) :=
  occupied L x * (60 / degree L A x * bit L A x i)

private theorem prices (cov : Double L) (hw : ∀ i, A i → sumI (band L A i) ≤ 5)
    (p : Live L A i x) (z : count L x = 0) :
    5 * debit L A x i ≤ 6 * allAt i (share L A i) x := by
  let D u := degree L A (put x i u)
  obtain ⟨b,c,v,s,t,h⟩ := arrange D (axis x i)
  have a := odd_unique cov i x p.1.2.1
  rw [allAt,←h,put_back,show emptyAt L x = 1 by simp [emptyAt,z]] at a
  have val (u) (e : emptyAt L (put x i u) = 0) :
      share L A i (put x i u) = 60 / D u := by
    have f : count L (put x i u) ≠ 0 := by intro k; simp [emptyAt,k] at e
    simp [share,occupied,D,bit,f,moved p]
  rw [owner_charge p z,allAt,←h,put_back,val b (by omega),val c (by omega),val v (by omega)]
  have lim := pressure p z
  rw [allAt,←h,put_back] at lim
  change degree L A x + (D b + D c + D v) ≤ _ at lim
  have hi := hw i p.1.1
  have u (r) : 1 ≤ D r := (bounds (moved p r)).1
  have k (r) : D r ≤ 5 := Nat.le_trans (bounds (moved p r)).2 hi
  have solo := min_pay (t:=degree L A x) ⟨rfl,(bounds p).1,Nat.le_trans (bounds p).2 hi⟩
  have low (r) := (min_pay (t:=D r) ⟨rfl,u r,k r⟩).1
  by_cases big : 30 < 60 / degree L A x
  · have one := solo.2.2 big
    by_cases small : 60/D b + 60/D c + 60/D v < 60
    · have := (harsh ⟨rfl,u b,k b⟩ ⟨rfl,u c,k c⟩ ⟨rfl,u v,k v⟩ s t (by omega) small).2.2
      omega
    omega
  have := low b; have := low c; have := low v
  omega

private theorem line (cov : Double L) (hw : ∀ i, A i → sumI (band L A i) ≤ 5)
    (K : Window d → Nat) (stable : Stable L A K) (i : Fin d) :
    5 * census 1 1 (fun x => K x * debit L A x i) ≤ 6 * subtotal K (share L A i) := by
  let g x := K x * share L A i x
  have b (x) : g x * allAt i (owner L A i) x = g x := by
    by_cases p : Live L A i x
    · rw [only_one cov p,Nat.mul_one]
    simp [g,share,bit,p]
  have a (x) : 5 * (K x * debit L A x i) ≤ 6 * (owner L A i x * allAt i g x) := by
    by_cases p : Live L A i x
    · by_cases z : count L x = 0
      · have e : allAt i g x = K x * allAt i (share L A i) x := by
          simp only [allAt,sum4,sum3,g,stable i x p,Nat.mul_add]
        have o : owner L A i x = 1 := by simp [owner,emptyAt,z,bit,p]
        rw [o,Nat.one_mul,e,Nat.mul_left_comm 5,Nat.mul_left_comm 6]
        exact Nat.mul_le_mul_left _ (prices cov hw p z)
      simp [debit,owner,emptyAt,z]
    simp [debit,owner,bit,p]
  have f := census_mono 1 1 a
  rw [census_mul,census_mul,line_swap,funext b] at f
  exact f

private theorem exact60 (hw : ∀ i, A i → sumI (band L A i) ≤ 5)
    (e : degree L A x ≠ 0) : 60 / degree L A x * degree L A x = 60 := by
  obtain ⟨i,p⟩ := some_live e
  have := Nat.le_trans (bounds p).2 (hw i p.1.1)
  rcases (show degree L A x = 1 ∨ degree L A x = 2 ∨ degree L A x = 3 ∨
      degree L A x = 4 ∨ degree L A x = 5 by omega) with a|a|a|a|a <;> rw [a] <;> decide

theorem ratio_holes (cov : Double L) (hw : ∀ i, A i → sumI (band L A i) ≤ 5)
    (K : Window d → Nat) (a : ∀ x, K x ≠ 0 → count L x = 0 → active L A x = 1)
    (stable : Stable L A K) :
    5 * subtotal K (emptyAt L) ≤ 6 * subtotal K (occupied L) := by
  let D (i) (x) := K x * debit L A x i
  let P (i) (x) := K x * share L A i x
  have holes (x) : sumI (fun i => D i x) = 60 * (K x * emptyAt L x) := by
    by_cases m : K x = 0
    · simp [D,m,sumI_zero]
    by_cases z : count L x = 0
    · obtain ⟨i,p⟩ := live_hole (a x m z) z
      have l := (bounds p).1
      have e := exact60 hw (x:=x) (by omega)
      simp only [D,debit,owner,sumI_mul,degree,emptyAt,z,ite_true,Nat.one_mul,Nat.mul_one]
      unfold degree at e
      rw [e,Nat.mul_comm]
    simp [D,debit,owner,emptyAt,z,sumI_zero]
  have pos (x) : sumI (fun i => P i x) ≤ 60 * (K x * occupied L x) := by
    simp only [P,share,sumI_mul]
    change K x * (occupied L x * (60 / degree L A x * degree L A x)) ≤ _
    by_cases e : degree L A x = 0
    · simp [e]
    rw [exact60 hw e,Nat.mul_comm 60,Nat.mul_assoc]; exact Nat.le_refl _
  have b := sumI_mono (line cov hw K stable)
  change sumI (fun i => 5*census 1 1 (D i)) ≤ sumI (fun i => 6*census 1 1 (P i)) at b
  rw [sumI_mul,sumI_mul,←census_sumI 1 1 D,←census_sumI 1 1 P,funext holes,census_mul] at b
  have p := census_mono 1 1 pos
  rw [census_mul] at p
  unfold subtotal; omega

theorem ratio_five (cov : Double L) (hw : ∀ i, A i → sumI (band L A i) ≤ 5)
    (K : Window d → Nat) (a : ∀ x, K x ≠ 0 → active L A x = 1)
    (stable : Stable L A K) :
    5 * subtotal K (emptyAt L) ≤ 6 * subtotal K (occupied L) :=
  ratio_holes cov hw K (fun x u _ => a x u) stable

theorem rich_ratio (cov : Double L) (hw : ∀ i, A i → sumI (band L A i) ≤ 5)
    (K : Window d → Nat) (a : ∀ x, K x ≠ 0 → active L A x = 1)
    (stable : Stable L A K) (b : subtotal K (emptyAt L) ≤ 11 * subtotal K (high L)) :
    122 * census 1 1 K ≤ 121 * subtotal K (count L) := by
  have z := ratio_five cov hw K a stable
  have vol : census 1 1 K = subtotal K (emptyAt L) + subtotal K (occupied L) := by
    unfold subtotal; rw [←census_add]
    apply congrArg (census 1 1)
    funext x; unfold emptyAt occupied; split <;> simp
  have r : 2 * subtotal K (occupied L) + 2 * subtotal K (high L) ≤ subtotal K (count L) := by
    unfold subtotal; rw [←census_mul,←census_mul,←census_add]
    apply census_mono
    intro x
    rw [Nat.mul_left_comm 2,Nat.mul_left_comm 2 (K x) (high L x),←Nat.mul_add]
    apply Nat.mul_le_mul_left
    have e : count L x % 4 + 2*carry L x = 2 := carry_formula cov _
    unfold high occupied; split <;> split <;> omega
  omega

theorem rich (cov : Double L) (hw : ∀ i, A i → sumI (band L A i) ≤ 5)
    (K : Window d → Nat) (a : ∀ x, K x ≠ 0 → active L A x = 1)
    (stable : Stable L A K) (b : subtotal K (emptyAt L) ≤ 11 * subtotal K (high L)) :
    census 1 1 K ≤ subtotal K (count L) := by
  have := rich_ratio cov hw K a stable b
  omega

end Ternary.Active.Refine.Cascade.Outer
