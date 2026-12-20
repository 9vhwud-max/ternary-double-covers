import Ternary.CrossRisk

/-! Three central directions. Each central incidence takes one of
three tokens, and a peripheral line takes the remaining tokens only
if it starts at a hole missed by all three centers. -/
namespace Ternary.Active.Refine.Cascade.Crossing
open Lower Chart
open scoped Classical
variable {d : Nat} {L : List (Box d)} {C : Fin d → Prop} {i j k : Fin d}
  {K : Window d → Nat} {a x : Window d}

noncomputable def slots (C : Fin d → Prop) :=
  sumI (fun k => if C k then 1 else 0)

noncomputable def central (L : List (Box d)) (C : Fin d → Prop)
    (x : Window d) (k : Fin d) := if C k then vote L x k else 0

noncomputable def loadC (L : List (Box d)) (C : Fin d → Prop) (x : Window d) :=
  sumI (central L C x)

noncomputable def ties (L : List (Box d)) (C : Fin d → Prop) (x : Window d) :=
  emptyAt L x * (loadC L C x - 1)

def Issue (L : List (Box d)) (C : Fin d → Prop) (j k : Fin d) (x : Window d) :=
  count L x = 0 ∧ loadC L C x = 0 ∧ serves L k x ∧ (k = j → crowd L x = 1)

noncomputable def sent (L : List (Box d)) (C : Fin d → Prop) (j k : Fin d)
    (x : Window d) := if Issue L C j k x then 1 else 0

noncomputable def loadP (L : List (Box d)) (C : Fin d → Prop) (j : Fin d) (x : Window d) :=
  sumI (fun k => allAt k (sent L C j k) x)

noncomputable def excess (L : List (Box d)) (C : Fin d → Prop) (j : Fin d) (x : Window d) :=
  occupied L x * ((3 - loadC L C x) * (loadP L C j x - 1))

theorem central_cap (w : slots C ≤ 3) (x : Window d) : loadC L C x ≤ 3 := by
  apply Nat.le_trans _ w
  apply sumI_mono
  intro k
  unfold central vote
  split
  · split <;> omega
  omega

theorem missing (v : loadC L C x = 0) (p : serves L k x) : ¬ C k := by
  intro h
  have b := sumI_ge (central L C x) k
  change _ ≤ loadC L C x at b
  simp [central,h,vote,p,v] at b

theorem sent_origin (e : allAt k (sent L C j k) x ≠ 0) :
    ∃ v, Issue L C j k (put x k v) := by
  apply Classical.byContradiction; intro no
  have z (v) : ¬ Issue L C j k (put x k v) := fun h => no ⟨v,h⟩
  simp [sent,allAt,sum4,sum3,z] at e

theorem sent_serves (e : allAt k (sent L C j k) x ≠ 0) : serves L k x ∧ ¬ C k := by
  obtain ⟨v,_,z,p,_⟩ := sent_origin e
  have q := keep p (axis x k)
  rw [put_twice,put_back] at q
  exact ⟨q,missing z p⟩

theorem sent_unit (cov : Double L) (k : Fin d) (x : Window d) :
    allAt k (sent L C j k) x ≤ 1 := by
  by_cases e : allAt k (sent L C j k) x = 0
  · omega
  refine Nat.le_trans (Adapt.all_le ?_) (odd_unique cov k x (sent_serves e).1.1.1)
  intro y
  by_cases p : Issue L C j k y
  · simp [sent,p,emptyAt,p.1]
  simp [sent,p]

end Ternary.Active.Refine.Cascade.Crossing
