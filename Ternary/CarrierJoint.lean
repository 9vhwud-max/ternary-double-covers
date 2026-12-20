import Ternary.CarrierCatalogue

/-! A simultaneous two-tier inventory of actual carrier pairs. -/
namespace Ternary.Active.Refine.Foot.Offset.Carrier
open Lower Chart SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i : Fin d} {x : Window d}
  {K : Window d → Nat}

variable {b c : Box d} {j : Fin d}

/-- Completing occurrences in two distinct directions cannot be equal.
Their edge on the first direction would both miss and contain its symbol. -/
theorem distinct (p : Common L i x b c) (q : Common L j x b c) (ne : i ≠ j) :
    ∃ r ∈ L, ∃ s ∈ L, r ≠ s ∧
      edge (axis r i) (axis x i) = 0 ∧ edge (axis r j) (axis x j) = 1 ∧
      edge (axis s i) (axis x i) = 1 ∧ edge (axis s j) (axis x j) = 0 := by
  obtain ⟨_,_,r,m,_,u,v⟩ := p
  obtain ⟨_,_,s,n,_,a,t⟩ := q
  have e := t i (Ne.symm ne)
  exact ⟨r,m,s,n,fun h => by subst s; omega,u,v j ne,e,a⟩

noncomputable def joint (L : List (Box d)) (b c : Box d) (i : Fin d) :=
  sumI (fun j => if isPair (axis b j) = 1 ∧ isPair (axis c j) = 1
                 then splitAxes L b c i j else 0)

theorem supported {n : Nat} (f : Fan L b c n) :
    b ∈ L ∧ c ∈ L ∧ ∃ i, 4 ≤ sumI (splitAxes L b c i) ∧ n ≤ joint L b c i := by
  obtain ⟨x,k,q,u,v⟩ := f
  exact ⟨(marked.mp (show b ∈ atPoint L x by simp [q])).1,
    (marked.mp (show c ∈ atPoint L x by simp [q])).1,k,u,
    Nat.le_trans v (sumI_mono fun j => by
      by_cases h : Common L j x b c
      · simp [support,h,h.1,h.2.1]
      simp [support,h])⟩

/-- Charge one extra slot only if a four-fan can occur and the words
disagree on at most five axes of the full ambient grid. -/
noncomputable def additional (L : List (Box d)) (p : Box d × Box d) :=
  if Fan L p.1 p.2 4 ∧ dist p.1 p.2 ≤ 5 then 1 else 0

theorem per_pair (L : List (Box d)) (p : Box d × Box d) :
    32*price L p ≤ (40*2^d) * (1 + additional L p) := by
  by_cases a : Fan L p.1 p.2 4
  · by_cases k : dist p.1 p.2 ≤ 5
    · simp [additional,a,k]; have := (quote_cap L p).1; omega
    simp only [additional,a,k,and_false,ite_false,Nat.add_zero,Nat.mul_one]
    let r := dist p.1 p.2
    have z : 6 ≤ r := Nat.le_of_not_lt fun g => k (Nat.le_of_lt_succ g)
    have v : 64 ≤ 2^r := Nat.pow_le_pow_right (by decide : 0 < 2) z
    have c : 32*quote L p ≤ 40*2^r := by
      have u : top r ≤ 80 := by unfold top; repeat' first | omega | split
      rw [quote,ite_eq_left a]; unfold r at *; omega
    have e : r ≤ d := by
      unfold r dist
      have bd (n : Nat) (f : Fin n → Nat) (cap : ∀ i, f i ≤ 1) : sumI f ≤ n := by
        induction n with
        | zero => exact Nat.le_refl _
        | succ n ih =>
          rw [sumI]; have := cap 0; have := ih (fun i => f i.succ) (fun i => cap i.succ); omega
      apply bd; intro i; split <;> omega
    have t := Nat.mul_le_mul_right (2^(d-r)) c
    rw [Nat.mul_assoc,Nat.mul_assoc 40,←Nat.pow_add,Nat.add_sub_of_le e] at t
    exact t
  simpa [additional,a] using (quote_cap L p).2 a

theorem inventory (cov : Double L) (w : Five L) (C : List (Box d × Box d))
    (h : Covers L C) :
    96 * 2^d < 96 * L.length + (C.length + total C (additional L)) := by
  have b := total_le C _ _ (fun p _ => per_pair L p)
  have s (M : List (Box d × Box d)) :
      total M (fun p => 1 + additional L p) = M.length + total M (additional L) := by
    induction M with
    | nil => rfl
    | cons a m ih => rw [total_cons,total_cons,List.length_cons,ih]; omega
  rw [total_scale,total_scale,s,Nat.mul_assoc 40] at b
  have t := catalogue cov w C h
  have u := compulsory cov
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [Nat.mul_left_comm _ 96,←Nat.mul_pow,show 2*2=4 by decide,
    Nat.mul_add,Nat.mul_left_comm _ 96]
  omega

theorem sparse (cov : Double L) (w : Five L) (C : List (Box d × Box d))
    (h : Covers L C) (m : C.length + total C (additional L) ≤ 96) : 2^d ≤ L.length := by
  have := inventory cov w C h; omega

/-- A condition on common support alone. Only pairs splitting at least
four directions of a component have to be examined. -/
theorem limited (cov : Double L) (w : Five L)
    (small : ∀ b ∈ L, ∀ c ∈ L, ∀ i, 4 ≤ sumI (splitAxes L b c i) → joint L b c i ≤ 2) :
    2^d < L.length := by
  have no : Covers L [] := by
    apply full cov w
    intro b c e
    obtain ⟨m,n,k,q,t⟩ := supported e
    have := small b m c n k q; omega
  have h := scarcity cov w [] no
  simp at h
  omega

end Ternary.Active.Refine.Foot.Offset.Carrier
