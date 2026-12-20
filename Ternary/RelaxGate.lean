import Ternary.BlockTheorem

/-! Charge a sector by one chosen early axis. On its odd part use
the three positive positions. Where that axis is even, the later
axes can still pay: their odd moves preserve all earlier bits. -/
namespace Ternary.Active.Refine.Cascade.Relax
open Lower Chart
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {r : Nat} {i : Fin d} {x : Window d}

def Through (L : List (Box d)) (K : Window d → Nat) :=
  ∀ i x, field L i x % 2 = 1 → count L x = 0 → ∀ u, K (put x i u) = K x

def Above (L : List (Box d)) (r : Nat) (K : Window d → Nat) :=
  ∀ i x, r ≤ rank L i → field L i x % 2 = 1 → count L x = 0 →
    ∀ u, K (put x i u) = K x

def Front (L : List (Box d)) (r : Nat) (x : Window d) :=
  ∃ i, rank L i = r ∧ First L (fun _ => True) i x

noncomputable def sector (L : List (Box d)) (K : Window d → Nat) (r : Nat) (x : Window d) :=
  if Front L r x then K x else 0

def Later (L : List (Box d)) (r : Nat) (x : Window d) :=
  ∃ i, r < rank L i ∧ field L i x % 2 = 1

theorem unchanged {j : Fin d} (o : field L i x % 2 = 1) (h : rank L j < rank L i)
    (u : Cut) : field L j (put x i u) % 2 = field L j x % 2 :=
  Classical.byContradiction fun e => Nat.not_le_of_lt h (ordered i j ⟨x,u,o,e⟩)

theorem front_move (p : Front L r x) (a : r ≤ rank L i)
    (o : field L i x % 2 = 1) (u : Cut) : Front L r (put x i u) := by
  obtain ⟨j,h,b⟩ := p
  rcases Nat.eq_or_lt_of_le a with e|e
  · have v : First L (fun _ => True) i x :=
      ⟨trivial,o,fun k _ q => by rw [←e,←h]; exact b.2.2 _ trivial q⟩
    exact ⟨i,e.symm,preserve v u⟩
  refine ⟨j,h,trivial,(unchanged o (by omega : rank L j < rank L i) u).trans b.2.1,?_⟩
  intro k _ odd
  by_cases z : field L k x % 2 = 1
  · exact b.2.2 _ trivial z
  have := ordered i k (L:=L) ⟨x,u,o,by omega⟩
  omega

theorem above (p : Through L K) (r : Nat) : Above L r (sector L K r) := by
  intro i x a o z u
  have q : Front L r (put x i u) ↔ Front L r x := by
    refine ⟨fun b => ?_,fun b => front_move b a o u⟩
    have on : field L i (put x i u) % 2 = 1 := by rw [field_self,o]
    simpa only [put_twice,put_back] using front_move b a on (axis x i)
  simp only [sector,q,p i x o z u]

private theorem along (s : Above L r K) (a : r ≤ rank L i) (o : field L i x % 2 = 1)
    (q : ∃ u, count L (put x i u) = 0) (u : Cut) : K (put x i u) = K x := by
  obtain ⟨v,z⟩ := q
  have b := s i _ a (by rw [field_self,o]) z
  have l := b u; have t := b (axis x i)
  rw [put_twice] at l t; rw [put_back] at t
  exact l.trans t.symm

private theorem positive (cov : Double L) (s : Above L r K) (e : rank L i = r) :
    let U (x) := if field L i x % 2 = 1 then K x else 0
    3 * subtotal U (emptyAt L) ≤ subtotal U (occupied L) := by
  intro U
  let Z (x) := U x * emptyAt L x
  let P (x) := U x * occupied L x
  have row (x) : 3 * allAt i Z x ≤ allAt i P x := by
    by_cases o : field L i x % 2 = 1
    · by_cases h : ∃ u, count L (put x i u) = 0
      · have b := along s (Nat.le_of_eq e.symm) o h
        have eq (g : Window d → Nat) : allAt i (fun y => U y * g y) x = K x * allAt i g x := by
          simp only [allAt,sum4,sum3,U,field_self,o,ite_true,b,Nat.mul_add]
        unfold Z P; rw [eq,eq,Nat.mul_left_comm]
        apply Nat.mul_le_mul_left
        have sum (y) : emptyAt L y + occupied L y = 1 := by
          unfold emptyAt occupied; split <;> decide
        have := sum (put x i none); have := sum (put x i (some 0))
        have := sum (put x i (some 1)); have := sum (put x i (some 2))
        have := odd_unique cov i x o
        simp only [allAt,sum4,sum3] at *; omega
      have no (u) : count L (put x i u) ≠ 0 := fun g => h ⟨u,g⟩
      simp [Z,allAt,sum4,sum3,emptyAt,no]
    simp [Z,allAt,sum4,sum3,U,field_self,o]
  have a := census_mono 1 1 row
  rw [census_mul,average,average,Nat.mul_left_comm 3] at a
  exact Nat.le_of_mul_le_mul_left a (by decide)

noncomputable def ask (L : List (Box d)) (r : Nat) (x : Window d) (i : Fin d) :=
  if rank L i = r then
    if field L i x % 2 = 1 then 18 else if Later L r x then 5 else 0
  else 0

/-- A fixed early direction has a full 18-unit price at its own holes
and a 5-unit fallback price whenever a strictly later axis is odd. -/
theorem direction (cov : Double L) (w : Five L) (s : Above L r K) (i : Fin d) :
    subtotal K (fun x => emptyAt L x * ask L r x i) ≤
      (if rank L i = r then 1 else 0) * (6 * subtotal K (occupied L)) := by
  by_cases a : rank L i = r
  · let A j := r < rank L j
    let U (x) := if field L i x % 2 = 1 then K x else 0
    let F (x) := if field L i x % 2 = 1 then 0 else if Later L r x then K x else 0
    have b : 5 * subtotal F (emptyAt L) ≤ 6 * subtotal F (occupied L) := by
      apply Outer.ratio_holes cov (Block.width w A)
      · intro x k _
        by_cases l : Later L r x
        · exact ite_eq_left l
        simp [F,l] at k
      intro j x p u
      have t : r < rank L j := p.1.1
      have l : Later L r x := ⟨j,t,p.1.2.1⟩
      have m : Later L r (put x j u) := ⟨j,t,by rw [field_self,p.1.2.1]⟩
      simp only [F,l,m,ite_true,unchanged p.1.2.1 (by omega : rank L i < rank L j) u,
        along s (Nat.le_of_lt t) p.1.2.1 p.2 u]
    have g : 3 * subtotal U (emptyAt L) ≤ subtotal U (occupied L) := positive cov s a
    have p : subtotal U (occupied L) + subtotal F (occupied L) ≤ subtotal K (occupied L) := by
      unfold subtotal; rw [←census_add]
      apply census_mono; intro x
      by_cases o : field L i x % 2 = 1 <;> by_cases l : Later L r x <;> simp [U,F,o,l]
    have eq : subtotal K (fun x => emptyAt L x * ask L r x i) =
        18 * subtotal U (emptyAt L) + 5 * subtotal F (emptyAt L) := by
      unfold subtotal; rw [←census_mul,←census_mul,←census_add]
      apply congrArg (census 1 1); funext x
      by_cases o : field L i x % 2 = 1 <;> by_cases l : Later L r x <;>
        simp [ask,a,U,F,l,o,Nat.mul_comm,Nat.mul_left_comm]
    rw [eq,ite_eq_left a,Nat.one_mul]; omega
  simp [subtotal,ask,a,census_const]

end Ternary.Active.Refine.Cascade.Relax
