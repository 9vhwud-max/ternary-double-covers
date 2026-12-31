import Ternary.SandwingOrder

/-! The three equality indicators for a point. -/
namespace Ternary.Windhover
open Cycle Lift
set_option maxHeartbeats 6630000
set_option maxRecDepth 6636

open Rustywing Amberwing Greenbrow Nightbird Emutail Rosetail Sandwing
variable {d : Nat} {L : List Tile} {b : Tile} {x : Pt}

def tests (x : Pt) (b : Tile) : Nat :=
  tri (fun i => if b = paint i x then 1 else 0)

theorem tests_le (e : 1 ≤ x.length) (b : Tile) : tests x b ≤ inc b x := by
  have p : paint 0 x ≠ paint 1 x := paint_ne e (by decide)
  have q : paint 0 x ≠ paint 2 x := paint_ne e (by decide)
  have r : paint 1 x ≠ paint 2 x := paint_ne e (by decide)
  by_cases a : b=paint 0 x
  · subst b; simp [tests,tri,p,q,paint_inc]
  by_cases v : b=paint 1 x
  · subst b; simp [tests,tri,Ne.symm p,r,paint_inc]
  by_cases w : b=paint 2 x
  · subst b; simp [tests,tri,Ne.symm q,Ne.symm r,paint_inc]
  simp [tests,tri,a,v,w]

theorem actual {x : Pt} {b : Tile} (h : tests x b < inc b x) :
    inc b x = 1 ∧ ¬Canonical b := by
  have k : inc b x ≤ 1 := by
    clear h
    induction b generalizing x with
    | nil => cases x <;> simp [inc]
    | cons a b ih =>
      cases x with
      | nil => exact Nat.zero_le _
      | cons i x =>
        rcases hit_vals a i with q|q <;> simp [inc,q,ih]
  have v : inc b x = 1 := by omega
  refine ⟨v,?_⟩
  intro u
  obtain ⟨a,j⟩ := unique u v
  rw [v] at h
  rcases hues a with rfl|rfl|rfl <;> simp [tests,tri,j] at h <;> omega

theorem eq_sum (L : List Tile) (b : Tile) :
    (L.map (fun t => if t=b then 1 else 0)).sum = L.count b := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.map_cons,List.sum_cons,ih]
    by_cases k : a=b
    · subst a; simp [Nat.add_comm]
    simp [k]

theorem all_tests (L : List Tile) (x : Pt) :
    (L.map (tests x)).sum = tri (fun i => L.count (paint i x)) := by
  unfold tests
  rw [tri_sum L (fun i b => if b=paint i x then 1 else 0)]
  simp only [eq_sum]

end Ternary.Windhover
