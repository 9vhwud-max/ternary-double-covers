import Ternary.HardFaces

/-! A free row has four interior coordinates. A free cell has three.
A fixed star is harmless whenever its line crosses out of Y: the
local shield then rules out an odd field in this direction. -/
namespace Ternary.Active.Refine.Cascade
open Chart Lower
open scoped Classical
variable {d : Nat} {L : List (Box d)} {A : Fin d → Prop} {i j : Fin d}
    {K : Window d → Nat}

private theorem pair_mask (A : Fin d → Prop) :
    ∃ a : Word Bool d, Active.marked a = size A ∧ ∀ i, axis a i = true ↔ ¬ A i := by
  induction d with
  | zero => exact ⟨(),rfl,fun i => Fin.elim0 i⟩
  | succ n ih =>
    let B := fun i : Fin n => A i.succ
    obtain ⟨b,s,e⟩ := ih B
    refine ⟨(if ¬ A 0 then true else false,b),?_,?_⟩
    · change (if (if ¬ A 0 then true else false) then 1 else 0) + Active.marked b =
        (if ¬ A 0 then 1 else 0) + size B
      by_cases z : A 0 <;> simp [z,s]
    intro i
    cases i using Fin.cases with
    | zero =>
      change (if ¬ A 0 then true else false) = true ↔ ¬ A 0
      simp
    | succ i => exact e i

private theorem shrink_size (ai : ¬ A i) :
    size (fun k => A k ∨ k=i) + 1 = size A := by
  suffices ∀ B : Fin d → Prop, (∀ k, B k ↔ A k ∨ k=i) → size B + 1 = size A
    from this _ (fun _ => Iff.rfl)
  intro B b
  have e (k) : (if ¬B k then 1 else 0) + (if k=i then 1 else 0) = (if ¬A k then 1 else 0) := by
    by_cases h : k=i
    · subst k; simp [b,ai]
    simp [b,h]
  have q := congrArg sumI (funext e)
  rw [sumI_add,sumI_delta] at q
  exact q

private theorem protected_price {r m : Nat} (cov : Double L)
    (price : ∀ l : List (Box r), Modular l → m ≤ l.length)
    (B : Fin d → Prop) (sz : size B = r)
    (fixed : ∀ k, ¬B k → ∀ x u, K (put x k u) = K x)
    (off : ∀ x, K x ≠ 0 → ∀ k, B k → axis x k = none → field L k x % 2 ≠ 1) :
    Invoice L m (2^r) K := by
  obtain ⟨a,s,e⟩ := pair_mask B
  refine local_mask price a (s.trans sz) (fun k h => fixed k ((e k).mp h)) ?_
  intro x nz hc
  have t (k) : term L x k % 2 = (0:Nat)%2 := by
    unfold term; split
    · rename_i st
      have b : B k := Classical.byContradiction fun n => hc k ((e k).mpr n) st
      have := off x nz k b st
      omega
    rfl
  have h : carry L x = 0 := by
    have q := mod_sum (g:=fun _ => 0) t
    rw [sumI_zero] at q
    exact q
  have c : count L x % 4 + 2*carry L x = 2 := carry_formula cov x
  omega

private theorem free_site (sub : ∀ x, K x ≤ Y L A x) (x) (nz : K x ≠ 0) : Y L A x = 1 := by
  have := sub x
  have := outside_odd (L:=L) (A:=A) x
  omega

theorem row_cost (cov : Double L) (five : size A = 5) (ai : ¬ A i)
    (sub : ∀ x, K x ≤ Y L A x)
    (fixed : ∀ k, ¬A k → k ≠ i → ∀ x u, K (put x k u) = K x)
    (letter : ∀ x, K x ≠ 0 → axis x i ≠ none) : Invoice L 21 16 K := by
  refine protected_price cov (fun _ => Modular.four) (fun k => A k ∨ k=i)
    (by have := shrink_size ai; omega)
    (fun k h => fixed k (fun a => h (.inl a)) (fun e => h (.inr e))) ?_
  rintro x nz k (a|rfl) st g
  · exact Y_eq.mp (free_site sub x nz) ⟨k,a,g⟩
  exact letter x nz st

/-- Only ask about exterior inactivity on odd lines meeting this mask. -/
def Shield (L : List (Box d)) (A : Fin d → Prop) (K : Window d → Nat) :=
  ∀ i, ¬A i → ∀ x, K x ≠ 0 → field L i x % 2 = 1 → ∀ u, Y L A (put x i u) = Y L A x

theorem shield_sink (sink : ∀ i j, ¬A i → A j → ¬changes L i j) (K : Window d → Nat) : Shield L A K := by
  intro i a x _ o u
  simpa only [remaining,Nat.sub_zero] using
    odd_stable sink (K:=fun _ => 0) (fun _ _ _ _ => rfl) i a x o u

private theorem safe_off (shield : Shield L A K)
    (sub : ∀ x, K x ≤ Y L A x) (ai : ¬ A i)
    (safe : ∀ x, K x ≠ 0 → axis x i ≠ none ∨ ∃ u, Y L A (put x i u) = 0)
    (x) (nz : K x ≠ 0) (st : axis x i = none) : field L i x % 2 ≠ 1 := by
  intro g
  obtain ⟨u,h⟩ := (safe x nz).resolve_left (fun e => e st)
  have eq := shield i ai x nz g u
  rw [h,free_site sub x nz] at eq
  contradiction

theorem cell_cost (cov : Double L) (five : size A = 5)
    (shield : Shield L A K)
    (ai : ¬A i) (aj : ¬A j) (ne : i ≠ j) (sub : ∀ x, K x ≤ Y L A x)
    (fixed : ∀ k, ¬A k → k ≠ i → k ≠ j → ∀ x u, K (put x k u) = K x)
    (safei : ∀ x, K x ≠ 0 → axis x i ≠ none ∨ ∃ u, Y L A (put x i u) = 0)
    (safej : ∀ x, K x ≠ 0 → axis x j ≠ none ∨ ∃ u, Y L A (put x j u) = 0) :
    Invoice L 11 8 K := by
  let B := fun k => A k ∨ k=i
  have b : ¬B j := fun h => h.elim aj ne.symm
  have a : size B + 1 = size A := shrink_size ai
  refine protected_price cov (fun _ => Modular.sound cert3) (fun k => B k ∨ k=j)
    (by have := shrink_size b; omega) ?_ ?_
  · exact fun k h => fixed k (fun a => h (.inl (.inl a))) (fun e => h (.inl (.inr e)))
      (fun e => h (.inr e))
  rintro x nz k ((p|rfl)|rfl) st g
  · exact Y_eq.mp (free_site sub x nz) ⟨k,p,g⟩
  · exact safe_off shield sub ai safei x nz st g
  exact safe_off shield sub aj safej x nz st g

end Ternary.Active.Refine.Cascade
