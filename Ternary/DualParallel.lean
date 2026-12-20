import Ternary.DualReady

/-! A high price for a single box pair requires parallel charged
windows in every direction of agreement, even across distinct islands. -/
namespace Ternary.Active.Refine.Foot.Offset.Dual
open Lower Chart SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {K : Window d → Nat}

open Carrier
variable {p : Pair d}

def Claim (L : List (Box d)) (K : Window d → Nat) (p : Pair d) (x : Window d) :=
  K x = 1 ∧ load L x ≠ 0 ∧ atPoint L x = [p.1,p.2]

def Parallel (L : List (Box d)) (K : Window d → Nat) (p : Pair d) :=
  ∀ j, axis p.1 j = axis p.2 j → ∃ x u v, u ≠ v ∧
    Claim L K p (put x j u) ∧ Claim L K p (put x j v)

noncomputable def used (L : List (Box d)) (K : Window d → Nat) (p : Pair d) (x : Window d) :=
  if Claim L K p x then load L x else 0

noncomputable def amount (L : List (Box d)) (K : Window d → Nat) (p : Pair d) :=
  census 1 1 (used L K p)

theorem physical_cap (cov : Double L) (w : Five L) (K : Window d → Nat) (p : Pair d) :
    amount L K p ≤ premiumCap L p := by
  apply census_mono
  intro y; unfold used; split
  · rename_i h; exact bill_bound cov w h.2.1 h.2.2
  exact Nat.zero_le _

private theorem one (f : Cut → Nat) (r : Nat)
    (bound : ∀ u, f u ≤ r) (uniq : ∀ u v, u ≠ v → f u = 0 ∨ f v = 0) :
    sum4 f ≤ r := by
  have := uniq none (some 0) (by decide)
  have := uniq none (some 1) (by decide)
  have := uniq none (some 2) (by decide)
  have := uniq (some 0) (some 1) (by decide)
  have := uniq (some 0) (some 2) (by decide)
  have := uniq (some 1) (some 2) (by decide)
  have := bound none; have := bound (some 0); have := bound (some 1); have := bound (some 2)
  simp only [sum4,sum3]; omega

def jointHit (p : Pair d) (x : Window d) := oddHit x p.1 * oddHit x p.2

theorem twin_line (cov : Double L) (w : Five L) (j : Fin d)
    (a : axis p.1 j = axis p.2 j) (x : Window d)
    (no : ∀ u v, u ≠ v → ¬ (Claim L K p (put x j u) ∧ Claim L K p (put x j v))) :
    2 * allAt j (used L K p) x ≤ quote L p * allAt j (jointHit p) x := by
  have h : allAt j (used L K p) x ≤ quote L p := by
    apply one
    · intro u; unfold used; split
      · rename_i r; exact (rated cov w r.2.1 r.2.2).2
      exact Nat.zero_le _
    intro u v n; have := no u v n
    by_cases q : Claim L K p (put x j u)
    · exact Or.inr (ite_eq_right fun z => this ⟨q,z⟩)
    exact Or.inl (ite_eq_right q)
  by_cases b : ∃ u, Claim L K p (put x j u)
  · obtain ⟨u,g⟩ := b
    have tr (t : Box d) (m : t ∈ atPoint L (put x j u)) :
        ∀ v, oddHit (put x j v) t = edge (axis t j) v := by
      obtain ⟨m,q⟩ := Foot.Offset.Carrier.marked.mp m
      exact in_line (List.mem_filter.mp (carried m q)).2
    have b := tr p.1 (by simp [g.2.2])
    have c := tr p.2 (by simp [g.2.2])
    have two : allAt j (jointHit p) x = 2 := by
      simp only [allAt,jointHit,b,c,a]
      generalize axis p.2 j = s
      cases s <;> rename_i u <;> revert u <;> decide
    rw [two]; omega
  have z (u) : used L K p (put x j u) = 0 := ite_eq_right fun h => b ⟨u,h⟩
  simp [allAt,sum4,sum3,z]

theorem half (cov : Double L) (w : Five L) (no : ¬Parallel L K p) :
    2 * amount L K p ≤ Carrier.price L p := by
  obtain ⟨j,a,t⟩ : ∃ j, axis p.1 j = axis p.2 j ∧
      ∀ x u v, u ≠ v → ¬(Claim L K p (put x j u) ∧ Claim L K p (put x j v)) := by
    apply Classical.byContradiction; intro neg
    apply no; intro j e; apply Classical.byContradiction; intro fail
    exact neg ⟨j,e,fun x u v n q => fail ⟨x,u,v,n,q⟩⟩
  have m := census_mono 1 1 (fun x => twin_line cov w j a x (t x))
  rw [census_mul,census_mul,average,average,Nat.mul_left_comm (quote _ _) 4] at m
  have g : census 1 1 (jointHit p) ≤ 2^(d-dist p.1 p.2) := (overlap_size p.1 p.2).2
  have := Nat.mul_le_mul_left (quote L p) g
  unfold amount Carrier.price; omega

noncomputable def doubleSlot (L : List (Box d)) (K : Window d → Nat) (p : Pair d) :=
  if Parallel L K p then additional L p else 0

theorem capacity (cov : Double L) (w : Five L) (K : Window d → Nat) (p : Pair d) :
    32*amount L K p ≤ (40*2^d)*(1+doubleSlot L K p) := by
  unfold doubleSlot
  split
  · have := per_pair L p
    have := Nat.le_trans (physical_cap cov w K p) (volume_cap L p)
    omega
  rename_i n
  have := half cov w n
  have := (quote_cap L p).1
  omega

end Ternary.Active.Refine.Foot.Offset.Dual
