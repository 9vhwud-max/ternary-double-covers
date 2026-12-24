import Ternary.ThornTypes

/-! Every actual sorted pair is represented by the rank scan. -/
namespace Ternary.Thorn
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

structure Fair (y : Grade) : Prop where
  floor : 21 ≤ y.total
  bill : 46 ≤ y.tax
  two : 6 ≤ 3*y.a+2*y.b
  small : y.total ≤ 22 → y ∈ cheap
  min : y.total = 21 → y = optimum

theorem Fair.allowed {y : Grade} (h : Fair y) : y.ok = true := by
  unfold Grade.ok
  split
  · exact List.contains_iff_mem.mpr (h.small (by assumption))
  · rw [Bool.and_eq_true]
    exact ⟨decide_eq_true h.bill,decide_eq_true h.two⟩

theorem Fair.points {y : Grade} (h : Fair y) (e : y.total ≤ 22) : y.a ≤ 2 := by
  have w : cheap.all (fun g => decide (g.a ≤ 2)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp w y (h.small e))

theorem Fair.full {y : Grade} (h : Fair y) (e : y.total ≤ 22) : 48 ≤ 2*y.total+y.r := by
  have w : cheap.all (fun g => decide (48 ≤ 2*g.total+g.r)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp w y (h.small e))

theorem grade_le {x y : Grade} : x.under y = true ↔
    x.a ≤ y.a ∧ x.b ≤ y.b ∧ x.c ≤ y.c ∧ x.t ≤ y.t ∧ x.r ≤ y.r := by
  simp [Grade.under,and_assoc]

/-- A sorted pair of further sections. The minimum section is the third
summand of the incidence budget, written first. -/
structure Rated (s : Slot) (y z : Grade) : Prop where
  fy : Fair y
  fz : Fair z
  uy : y.under s.v = true
  uz : z.under s.v = true
  us : optimum.under s.v = true
  ord : y.total ≤ z.total
  sum : s.u = (optimum.plus y).plus z
  width : s.n = 21 + y.total + z.total
  last : 144 ≤ 2*s.n+s.u.r

variable {s : Slot} {y z : Grade}

theorem Rated.leftover (p : Rated s y z) : s.left = y.plus z := by
  rw [Slot.left,p.sum]
  simp [Grade.diff,Grade.plus,Nat.add_assoc]

theorem Rated.room (p : Rated s y z) : s.i ≤ y.a ∧ s.k ≤ y.c := by
  have q := grade_le.mp p.uz
  have r := p.sum
  simp only [Slot.u,Slot.pay,Grade.plus,optimum,Grade.mk.injEq] at r
  omega

theorem Rated.possible (p : Rated s y z) : Thorn.possible s y = true := by
  have r : (y.plus z).diff y = z := by simp [Grade.diff,Grade.plus]
  have a : y.under (y.plus z) = true := by simp [grade_le,Grade.plus]
  have b : 21+2*y.total ≤ s.n := by have := p.width; have := p.ord; omega
  simp only [Thorn.possible,p.leftover,r,p.uy,p.uz,decide_eq_true b,
    decide_eq_true p.room.1,decide_eq_true p.room.2,a,p.fz.allowed,Bool.true_and]

theorem Rated.short (p : Rated s y z) (n : s.n ≤ 64) : y = optimum := by
  have := p.width
  have := p.ord
  have := p.fy.floor
  exact p.fy.min (by omega)

theorem Rated.middle (p : Rated s y z) (n : s.n < 67) : y.total ≤ 22 := by
  have := p.width; have := p.ord; omega

theorem Rated.two (p : Rated s y z) (n : s.n < 67) : s.i ≤ 2 :=
  Nat.le_trans p.room.1 (p.fy.points (p.middle n))

theorem Rated.qual (p : Rated s y z) :
    146 ≤ s.u.tax ∧ (decide (67 ≤ s.n) ||
    (decide (s.i ≤ 2) &&
      (if s.n ≤ 64 || (s.n == 65 && 4 < s.u.a) then Thorn.possible s optimum
       else cheap.any (Thorn.possible s)))) = true := by
  constructor
  · have e := p.fy.bill; have f := p.fz.bill
    rw [p.sum]
    simp only [Grade.tax,optimum,Grade.plus] at e f ⊢
    omega
  by_cases b : 67 ≤ s.n
  · simp [b]
  have h : s.n < 67 := by omega
  rw [Bool.or_eq_true,Bool.and_eq_true]
  refine Or.inr ⟨decide_eq_true (p.two h),?_⟩
  split
  · rename_i a
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at a
    suffices y=optimum by rw [← this]; exact p.possible
    rcases a with b | ⟨b,c⟩
    · exact p.short b
    have k := p.width
    have e := p.fy.floor
    by_cases v : y.total=21
    · exact p.fy.min v
    have m := p.fz.points (by omega)
    have n := p.fy.points (p.middle h)
    rw [p.sum] at c
    simp only [Grade.plus,optimum] at c
    omega
  · exact List.any_eq_true.mpr ⟨_,p.fy.small (p.middle h),p.possible⟩

end Ternary.Thorn
