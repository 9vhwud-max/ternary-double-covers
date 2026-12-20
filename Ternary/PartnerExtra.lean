import Ternary.FootFinite

/-! Projecting only boxes which meet the chosen mask leaves a
nonnegative residual represented by a second list of boxes. -/
namespace Ternary.Active.Refine.Foot.Mixed
open Chart Lower SupportCode
variable {d : Nat} {f : Fin d → Nat} {a : Window d} {K : Window d → Nat}

theorem extraList (q : Section f a 5) (fix : Fixed f a K) (L : List (Box d)) :
    ∃ R : List (Box 5), ∀ x, count L (q.lift x) = count (q.project K L) x + count R x := by
  induction L with
  | nil => exact ⟨[],by simp [count,Section.project]⟩
  | cons b l ih =>
    obtain ⟨R,t⟩ := ih
    by_cases e : area K b = 0
    · have rem : q.project K (b::l) = q.project K l := by simp [Section.project,e]
      by_cases h : ∃ y, oddHit (q.lift y) b ≠ 0
      · obtain ⟨y,hy⟩ := h
        refine ⟨q.side b::R,fun x => ?_⟩
        rw [rem]
        change oddHit (q.lift x) b + count l (q.lift x) =
          count (q.project K l) x + (oddHit x (q.side b) + count R x)
        rw [q.trace b y hy x,t]; omega
      refine ⟨R,fun x => ?_⟩
      rw [rem]
      change oddHit (q.lift x) b + count l (q.lift x) = _
      have z : oddHit (q.lift x) b = 0 := Classical.byContradiction fun n => h ⟨x,n⟩
      rw [z,Nat.zero_add,t]
    have keep : q.project K (b::l) = q.side b :: q.project K l := by simp [Section.project,e]
    refine ⟨R,fun x => ?_⟩
    rw [keep]
    change oddHit (q.lift x) b + count l (q.lift x) =
      oddHit x (q.side b) + count (q.project K l) x + count R x
    rw [(q.restrict_hits fix b e).1 x,t,Nat.add_assoc]

theorem extraD (q : Section f a 5) (fix : Fixed f a K) (L : List (Box d))
    (i : Fin 5) (x : Window 5) (u : Cut) :
    2 * (count L (q.lift (put x i u)) - count (q.project K L) (put x i u)) ≤
      allAt i (fun y => count L (q.lift y) - count (q.project K L) y) x := by
  obtain ⟨R,p⟩ := extraList q fix L
  simp only [p,Nat.add_sub_cancel_left]
  exact doubled R i x u

end Ternary.Active.Refine.Foot.Mixed
