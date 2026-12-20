import Ternary.CrossIsland

/-! Exact shortfall on a deleted line. Rivals are actual productive
lines of the same island. No purchase of a missing contact is allowed. -/
namespace Ternary.Active.Refine.Cascade.Crossing
open Lower Chart Outer
open scoped Classical
variable {d : Nat} {L : List (Box d)} {A : Fin d → Prop} {i j k : Fin d}
  {K : Window d → Nat} {a x : Window d}

noncomputable def incomeAt (L : List (Box d)) (K : Window d → Nat)
    (j : Fin d) (x : Window d) := allAt j (price L (omitOne L K j)) x

def Deep (L : List (Box d)) (K : Window d → Nat) (i j : Fin d) (x : Window d) :=
  Lone L i j x ∧ incomeAt L K j x < 108

noncomputable def deepAt (L : List (Box d)) (K : Window d → Nat)
    (i j : Fin d) (x : Window d) := if Deep L K i j x then 1 else 0

noncomputable def short (L : List (Box d)) (K : Window d → Nat)
    (i j : Fin d) (x : Window d) := loneAt L i j x * (108 - incomeAt L K j x)

theorem breadth (s : Island L K a i) (m : K x ≠ 0) (p : serves L j x) :
    sumI (rival L j x) + crowd L x ≤ width L K := by
  unfold crowd width
  rw [←sumI_add]
  apply sumI_mono
  intro k
  by_cases v : Used L K k
  · rw [ite_eq_left v]
    apply Nat.le_trans (rival_component p k)
    unfold component; split <;> omega
  have n (t) : ¬serves L k (put x j t) := fun q =>
    v ⟨_,by rw [s.closed x _ p t]; exact m,q⟩
  have no : ¬ serves L k x := fun q => v ⟨x,m,q⟩
  simp [rival,vote,no,n]

theorem actual_contact (s : Island L K a i) (m : K x ≠ 0) (p : serves L j x)
    (r : rival L j x k ≠ 0) :
    k ≠ j ∧ changes L j k ∧ rank L k = rank L j ∧
    ∃ v, K (put x j v) ≠ 0 ∧ serves L k (put x j v) := by
  unfold rival at r
  split at r
  · rename_i h
    obtain ⟨_,e,v,q⟩ := h
    have z : K (put x j v) ≠ 0 := by rw [s.closed _ _ p v]; exact m
    have b := q.1.1
    exact ⟨fun eq => by subst k; rw [p.1.1] at e; contradiction,
      ⟨x,v,p.1.1,by omega⟩,(same_rank s (j:=k) ⟨_,z,q⟩).trans
        (same_rank s (j:=j) ⟨_,m,p⟩).symm,v,z,q⟩
  contradiction

private theorem unit_price (cov : Double L) (A : Fin d → Prop) (x : Window d) :
    let q := degree L A x
    let u := unspent L A x
    36 * occupied L x ≤ u + 12 * q ∧ 84 * occupied L x ≤ u + 36 * q ∧
    (u < 108 → 0 < count L x → count L x = 2 ∧ 1 ≤ q ∧ q ≤ 5) := by
  have h : count L x % 4 + 2 * carry L x = 2 := carry_formula cov x
  dsimp only [unspent,fee,occupied]
  by_cases z : count L x = 0
  · simp [z]
  simp only [ite_eq_right z,Nat.one_mul]
  by_cases b : 6 ≤ degree L A x
  · rw [Nat.sub_eq_zero_of_le b,Nat.mul_zero,Nat.zero_mul]
    omega
  rcases (show degree L A x = 0 ∨ degree L A x = 1 ∨ degree L A x = 2 ∨
      degree L A x = 3 ∨ degree L A x = 4 ∨ degree L A x = 5 by omega)
    with e|e|e|e|e|e <;> rw [e] <;> omega

private theorem length_three (cov : Double L) (p : serves L j x) (z : count L x = 0) :
    allAt j (occupied L) x = 3 := by
  have h := odd_unique cov j x p.1.1
  have u := Adapt.all_ge j (emptyAt L) x (axis x j)
  rw [put_back,show emptyAt L x = 1 by simp [emptyAt,z]] at u
  have e (v) : emptyAt L (put x j v) + occupied L (put x j v) = 1 := by
    simp [emptyAt,occupied]; split <;> simp
  have := e none; have := e (some 0); have := e (some 1); have := e (some 2)
  simp only [allAt,sum4,sum3] at h u ⊢
  omega

theorem line_bounds (cov : Double L) (s : Island L K a i) (u : Used L K j)
    (m : K x ≠ 0) (l : Lone L i j x) :
    let A := omitOne L K j
    let T := allAt j (degree L A) x
    let R := allAt j (returned L A) x
    T ≤ 2 * sumI (rival L j x) ∧
    108 + R ≤ incomeAt L K j x + 12*T ∧
    252 + R ≤ incomeAt L K j x + 36*T := by
  let A := omitOne L K j
  obtain ⟨p,e⟩ := lone_serves s u m l
  have h := Refine.pressure x p l.1
  have q (v) : degree L A (put x j v) + 1 = crowd L (put x j v) :=
    degree_drop s (by rw [s.closed _ _ p v]; exact m) (keep p v)
  have t := length_three cov p l.1
  have b := Adapt.all_le (i:=j) (x:=x) (fun y => (unit_price cov A y).1)
  have c := Adapt.all_le (i:=j) (x:=x) (fun y => (unit_price cov A y).2.1)
  rw [e] at h
  simp only [allAt,sum4,sum3,←q] at h
  dsimp only
  simp only [incomeAt,price,allAt,sum4,sum3] at b c t ⊢
  unfold A at *
  omega

theorem obstruction (cov : Double L) (s : Island L K a i) (u : Used L K j)
    (m : K x ≠ 0) (b : Deep L K i j x) :
    3 ≤ sumI (rival L j x) ∧ 5 ≤ allAt j (degree L (omitOne L K j)) x ∧
    ∀ v, 0 < count L (put x j v) →
      count L (put x j v) = 2 ∧ ∃ k, k ≠ j ∧ serves L k (put x j v) ∧ changes L j k := by
  obtain ⟨l,g⟩ := b
  obtain ⟨f,_,h⟩ := line_bounds cov s u m l
  refine ⟨by omega,by omega,?_⟩
  intro v z
  let A := omitOne L K j
  have r : price L A (put x j v) < 108 := Nat.lt_of_le_of_lt (Adapt.all_ge _ _ _ v) g
  have a := (unit_price cov A (put x j v)).2.2 (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) r) z
  obtain ⟨k,t⟩ := some_live (show degree L A (put x j v) ≠ 0 by have := a.2.1; omega)
  have p := (lone_serves s u m l).1
  have n : K (put x j v) ≠ 0 := by rw [s.closed _ _ p v]; exact m
  have ne := t.1.1.2
  have eq := same_rank s t.1.1.1
  have odd := t.1.2.1
  have q : serves L k (put x j v) := by
    refine ⟨⟨odd,?_⟩,t.2⟩
    intro l o
    rw [eq,←same_rank s u]
    exact (keep p v).1.2 l o
  have no : field L k x % 2 ≠ 1 := fun e => ne (l.2.2 k eq e)
  exact ⟨a.1,k,ne,q,x,v,l.2.1,by omega⟩

theorem per_line (cov : Double L) (s : Island L K a i) (w : width L K ≤ 5)
    (u : Used L K j) (m : K x ≠ 0) (b : Deep L K i j x) :
    let R := allAt j (returned L (omitOne L K j)) x
    short L K i j x + R ≤ 96 ∧
    (sumI (rival L j x) ≤ 3 → short L K i j x + R ≤ 72) := by
  obtain ⟨l,g⟩ := b
  obtain ⟨f,t,h⟩ := line_bounds cov s u m l
  obtain ⟨q,e⟩ := lone_serves s u m l
  have := breadth s m q
  simp only [short,loneAt,ite_eq_left l,Nat.one_mul]
  omega

end Ternary.Active.Refine.Cascade.Crossing
