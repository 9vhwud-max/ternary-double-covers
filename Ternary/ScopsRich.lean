import Ternary.ScopsPass

/-! Every failure of strictness needs at least five distinct rich coordinates. -/
namespace Ternary.Scops
open Lower Chart
set_option maxHeartbeats 2820000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Littleauk
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
theorem every (d : Nat) : Goal d := by
  induction d with
  | zero =>
    intro A M p h _
    exact at_zero.basic _ _ p (fun i => Fin.elim0 i) 0 (by decide) (fills_zero h)
  | succ d ih => exact lift_goal ih

theorem four_rich (p : FlareCut.Balanced A) (h : Fills A M) (w : Small (Rich A)) :
    2^d+live A ≤ A.length+M.length := every d A M p h w

theorem mixed (h : Mixed A M) (w : Small (Rich A)) :
    2^d+live A ≤ A.length+M.length :=
  four_rich (fun x => by have := h x;omega) (Quartz.fills h) w

theorem strict (h : Double A) (w : Small (Rich A)) : 2^d < A.length := by
  have y : Mixed A [] := by intro x;rw [h x];rfl
  have t := mixed y w
  unfold live at t
  simp only [List.length_nil] at t
  have := Nat.two_pow_pos d
  split at t <;> omega

def Five (A : List (Box d)) := ∃ F : List (Fin d),
  F.Nodup ∧ F.length=5 ∧ ∀ i∈F, Rich A i

theorem distinct (h : ¬Small (Rich A)) : Five A := by
  apply Classical.byContradiction;intro y
  apply h
  intro i j k l q a b c r t z
  by_cases e : t∈[i,j,k,l]
  · simpa using e
  apply False.elim
  apply y
  refine ⟨[t,i,j,k,l],List.nodup_cons.mpr ⟨e,?_⟩,rfl,?_⟩
  · simp [q.ab,q.ac,q.ad,q.bc,q.bd,q.cd]
  intro v m
  simp at m
  rcases m with rfl|rfl|rfl|rfl|rfl <;> assumption

theorem five_mixed (h : Mixed A M) (z : A≠[]) (m : A.length+M.length≤2^d) : Five A := by
  apply distinct;intro w
  have y := mixed h w
  simp [live,z] at y
  omega

theorem five (h : Double A) (m : A.length≤2^d) : Five A := by
  apply distinct;intro w
  have := strict h w;omega

end Ternary.Scops
