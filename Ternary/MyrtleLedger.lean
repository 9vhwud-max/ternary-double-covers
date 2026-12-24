import Ternary.MyrtleUnits

/-! Global integer accounting for unordered triples; rounding is done before summation. -/
namespace Ternary.Myrtle
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora

variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {v w u : Z}

variable {f : Plan d}
abbrev Array3 (d : Nat) := Fin d → Fin d → Fin d → Nat

def once (F : Array3 d) (i j k : Fin d) :=
  if i < j ∧ j < k then F i j k else 0

theorem sym_counts (F : Array3 d)
    (s : ∀ i j k, F i j k = F j i k) (t : ∀ i j k, F i j k = F i k j)
    (z : ∀ i j k, ¬Distinct i j k → F i j k = 0) :
    sumT F = 6*sumT (once F) := by
  rw [← six_total]
  have e : F = Six (once F) := by
    funext i j k
    unfold Six once
    have a := s i j k
    have b := t i j k
    have c := s i k j
    have h := t j i k
    have r := t k i j
    have u := z i j k
    unfold Distinct at u
    by_cases ij : i < j <;> by_cases jk : j < k <;> by_cases ik : i < k <;> grind
  rw [← e]

theorem Route.diag_premiums (R : Route L f) (e : ¬Distinct i j k) :
    Six (premium L f) i j k = 0 := by
  unfold Distinct at e
  have a := R.diag (i:=i) (j:=j) (k:=k) (by unfold Distinct; grind)
  have b := R.diag (i:=j) (j:=i) (k:=k) (by unfold Distinct; grind)
  have c := R.diag (i:=i) (j:=k) (k:=j) (by unfold Distinct; grind)
  have h := R.diag (i:=k) (j:=i) (k:=j) (by unfold Distinct; grind)
  have r := R.diag (i:=k) (j:=j) (k:=i) (by unfold Distinct; grind)
  have w := R.diag (i:=j) (j:=k) (k:=i) (by unfold Distinct; grind)
  simp [Six,premium,a,b,c,h,r,w]

theorem Route.six_bundles (R : Route L f) :
    sumT (bundles L f) = 6*sumT (once (bundles L f)) := by
  apply sym_counts
  · intro i j k; unfold bundles; rw [six12 _ i j]
  · intro i j k; unfold bundles; rw [six23 _ i j]
  · intro i j k z; unfold bundles; rw [R.diag_premiums z]

theorem addT (F G : Array3 d) :
    sumT (fun i j k => F i j k + G i j k) = sumT F + sumT G := by
  simp only [sumT,sumI_add]

theorem mulT (a : Nat) (F : Array3 d) :
    sumT (fun i j k => a * F i j k) = a * sumT F := by
  simp only [sumT,sumI_mul]

theorem Route.budget (R : Route L f) (H : Base L) :
    sumT (bids L f) + 5 * ((sumT (premium L f)+3)/4) ≤ 3 * C L 3 ∧
    (Thick L → sumT (bids L f) + 2*sumT (premium L f) ≤ 3 * C L 3) := by
  have b := monoT (F := Six (premium L f)) (G := fun i j k => 4 * bundles L f i j k)
    (by intro i j k; unfold bundles; omega)
  rw [six_total,mulT,R.six_bundles] at b
  constructor
  · have c := monoT (F := fun i j k => Six (bids L f) i j k + 5 * bundles L f i j k)
      (G := fun i j k => 3 * size3 L i j k) (fun i j k => (R.price H i j k).1)
    rw [addT,mulT,mulT,six_total,R.six_bundles,size_total] at c
    omega
  intro e
  have c := monoT (F := fun i j k => Six (bids L f) i j k + 2 * Six (premium L f) i j k)
    (G := fun i j k => 3 * size3 L i j k) (fun i j k => (R.price H i j k).2 e)
  rw [addT,mulT,mulT,six_total,six_total,size_total] at c
  omega

/-- Exact aggregate vote demand and its active-direction part. -/
def demand (L : List (Box d)) := blanks L * (3*d - (3+C L 1/3))
def debt (L : List (Box d)) := blanks L * (3*axes L - C L 1/3)

theorem Base.aggregate (H : Base L) (f : Plan d) :
    sumT (bids L f) = demand L ∧ sumT (premium L f) = debt L := by
  have a := H.all_votes f
  have b := H.all_premiums f
  have c := H.cost
  have r : 9*d - (9+C L 1) = 3 * (3*d - (3+C L 1/3)) := by omega
  have s : 9*axes L - C L 1 = 3 * (3*axes L - C L 1/3) := by omega
  rw [r,Nat.mul_left_comm] at a
  rw [s,Nat.mul_left_comm] at b
  unfold demand debt
  omega

theorem Base.bound (H : Base L) :
    demand L + 5*((debt L+3)/4) ≤ 3*C L 3 ∧
    (Thick L → demand L + 2*debt L ≤ 3*C L 3) := by
  obtain ⟨f,R⟩ := H.choose
  have t := R.budget H
  rwa [(H.aggregate f).1,(H.aggregate f).2] at t

end Ternary.Myrtle
