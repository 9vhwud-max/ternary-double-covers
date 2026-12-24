import Ternary.IbisDegrees

/-! In the minimal matching every leaf has odd gap degree. -/
namespace Ternary.Ibis
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora Myrtle

variable {d : Nat} {L : List (Box d)} {s i j k : Fin d} {o : Fin d → Z} {f : Fin d → Fin d}

theorem star_odd (h : Double L) (a : C L 0 = 0) (b : C L 1 = 3)
    (c : C L 2 = 2*(d-1)) : d % 2 = 1 := by
  have p := low_residue h
  have q := parity3 d
  split at q <;> omega

theorem leaf_degree (M : Matching L s f) (a : i ≠ s) :
    degree L s i + 1 = d-1 := by
  have p := match_block M i a
  have r := p.gap_row
  rw [marked_eq (match_block M _ p.right),(match_marks M).1,(match_marks M).2] at r
  unfold degree; omega

theorem odd_match (M : Matching L s f) (q : d % 2 = 1) : odds L s = d-1 := by
  have t : (fun i => degree L s i % 2) = marked L s := by
    funext i
    by_cases e : i=s
    · subst i
      rw [marked_self,degree,funext (gap_center L s),sumI_mul]
      change free L s * marks L s % 2 = 0
      rw [(match_marks M).1,(match_marks M).2]; omega
    have r := leaf_degree M e
    rw [marked_eq (match_block M i e)]; omega
  rw [odds,t]; exact (match_marks M).1

theorem improved (h : Double L) (a : C L 0 = 0) (b : C L 1 = 3)
    (c : C L 2 = 2*(d-1)) :
    5*(d-1)^2 + (d-1) ≤ 6*C L 3 := by
  obtain ⟨s,u,t,f,M⟩ := matching h a b c
  obtain ⟨o,H⟩ := getHub h a b u t
  have r := parity_bound H
  rwa [match_count M,odd_match M (star_odd h a b c)] at r

theorem seven {B : List (Box 7)} (h : Double B) (a : C B 0 = 0)
    (b : C B 1 = 3) (c : C B 2 = 12) : 32 ≤ C B 3 := by
  have r := improved h a b c
  have p := low_residue h
  rw [a,b,c] at p
  change 186 ≤ 6*C B 3 at r
  change (54+8*C B 3) % 16 = 6 at p
  omega

theorem nine {B : List (Box 9)} (h : Double B) (a : C B 0 = 0)
    (b : C B 1 = 3) (c : C B 2 = 16) : 56 ≤ C B 3 := by
  have r := improved h a b c
  have p := low_residue h
  rw [a,b,c] at p
  change 328 ≤ 6*C B 3 at r
  change (70+8*C B 3) % 16 = 6 at p
  omega

end Ternary.Ibis
