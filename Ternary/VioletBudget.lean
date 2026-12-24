import Ternary.VioletWitness

/-! Simultaneous counts and a rank inequality with a stronger low-size form. -/
namespace Ternary.Violet
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

def many (L : List (Box 6)) (s : I) :=
  (if (restrictList L s 0).length=41 then 1 else 0) +
  (if (restrictList L s 1).length=41 then 1 else 0) +
  (if (restrictList L s 2).length=41 then 1 else 0)

variable {L : List (Box 6)} {s t : I}

theorem count_axis (L : List (Box 6)) (s : I) :
    many L s ≤ 3 ∧ (many L s = 3 → Full L s) ∧ (0 < many L s → Ready L s) := by
  constructor
  · unfold many
    split <;> split <;> split <;> decide
  constructor
  · intro k v
    unfold many at k
    unfold Minimum
    split at k <;> split at k <;> split at k <;> try contradiction
    rcases three_letters v with rfl|rfl|rfl <;> assumption
  intro k
  unfold many at k
  by_cases w : (restrictList L s 0).length=41
  · exact ⟨0,w⟩
  by_cases a : (restrictList L s 1).length=41
  · exact ⟨1,a⟩
  by_cases b : (restrictList L s 2).length=41
  · exact ⟨2,b⟩
  simp [w,a,b] at k

theorem count_cost (h : Double L) (s : I) : 126 ≤ depth L s + many L s := by
  have l (u : Letter) := five_exact.2 _ (restrict_double h s u)
  have := l 0; have := l 1; have := l 2
  unfold many depth
  split <;> split <;> split <;> omega

theorem point_budget {s a b : I} {m : Nat}
    (p : ∀ t, Ready L t → t=s ∨ t=a ∨ t=b) (w : ∀ t, t≠s → many L t ≤ m) :
    sumI (many L) ≤ 3+2*m := by
  have e (t : I) : many L t ≤
      3*(if t=s then 1 else 0)+m*(if t=a then 1 else 0)+m*(if t=b then 1 else 0) := by
    have k := count_axis L t
    by_cases n : t=s
    · rw [n] at k ⊢
      simp only [ite_true,Nat.mul_one]
      omega
    have y := w t n
    by_cases z : many L t = 0
    · omega
    rcases p t (k.2.2 (by omega)) with j|j|j
    · contradiction
    · simp only [j,ite_true,Nat.mul_one] at y ⊢
      omega
    · simp only [j,ite_true,Nat.mul_one] at y ⊢
      omega
  have r := sumI_mono e
  rw [sumI_add,sumI_add,sumI_mul,sumI_mul,sumI_mul,sumI_delta,sumI_delta,sumI_delta] at r
  omega

theorem many_bound (h : Double L) : sumI (many L) ≤ 9 ∧
    (L.length ≤ 80 → sumI (many L) ≤ 7) := by
  by_cases p : ∃ s, Full L s
  · obtain ⟨s,w⟩ := p
    obtain ⟨a,b,r,_,_,_⟩ := contains_three h (show Ready L s from ⟨0,w 0⟩)
    refine ⟨point_budget (m := 3) r (fun t _ => (count_axis L t).1),?_⟩
    intro u
    apply point_budget (m := 2) r
    intro t x
    obtain ⟨q,d,_⟩ := count_axis L t
    by_cases e : many L t=3
    · have := (two_full h w (d e) x.symm).1; omega
    omega
  have l (t) : many L t ≤ 2 := by
    obtain ⟨q,d,_⟩ := count_axis L t
    have v : many L t ≠ 3 := fun r => p ⟨t,d r⟩
    omega
  suffices sumI (many L) ≤ 7 by omega
  by_cases x : ∃ s, Ready L s
  · obtain ⟨s,w⟩ := x
    obtain ⟨a,b,r,_,_,_⟩ := contains_three h w
    exact point_budget (m := 2) r (fun t _ => l t)
  exact point_budget (s:=0) (a:=1) (b:=2) (m:=2)
    (fun t w => False.elim (x ⟨t,w⟩)) (fun t _ => l t)

private theorem sumI_constant (v : Nat) : sumI (fun _ : I => v) = 6*v := by
  simp [sumI]
  omega

theorem total_depth (L : List (Box 6)) :
    sumI (depth L) = total L (fun x => 6+pairs x) := by
  simp only [funext (depth_eq L),sumI_swap,bit,sumI_add,sumI_constant,sumI_pairs]

/-- A weight on the six-dimensional rank vector with an extra two units
at every size up to 80. -/
theorem mark_floor (h : Double L) :
    747 ≤ total L (fun x => 6+pairs x) ∧
    (L.length ≤ 80 → 749 ≤ total L (fun x => 6+pairs x)) := by
  have r := sumI_mono (count_cost h)
  rw [sumI_constant,sumI_add,total_depth] at r
  have := many_bound h
  omega

end Ternary.Violet
