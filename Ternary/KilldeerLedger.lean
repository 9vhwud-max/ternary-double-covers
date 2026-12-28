import Ternary.GuillemotWidth

/-! An exact front ledger when only the first axis is doubled. -/
namespace Ternary.Killdeer
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


/-- A pair on both transverse coordinates whose rear is not full,
missed by the two selected planes of the first coordinate. -/
def leak (s t j : I) (x : Box 6) : Nat :=
  if front s t j x=2 ∧ back s t j x<3 then 1 else 0

theorem paired_rule (d : Band L s t j α) {x : Box 6} (p : x∈L)
    (b : bit x s=1) (k : 2≤front s t j x) (r : back s t j x<3) :
    front s t j x=3 ∧ back s t j x=0 := by
  obtain ⟨u,n,a⟩ := band_hits x b α
  obtain ⟨y,z⟩ := J_shape (d u n) p a
  unfold front at *
  omega

theorem unselected (d : Band L s t j α) (f : Slot L true t j s v)
    {x : Box 6} (p : x∈L) (y : leak s t j x≠0) :
    bit x s=0 ∧ bit x t=1 ∧ bit x j=1 ∧ ht x t v=0 := by
  have m : front s t j x=2 ∧ back s t j x<3 := by
    unfold leak at y; split at y <;> first | assumption | contradiction
  have a : bit x s=0 := by
    rcases flag_alt x s with z|z
    · exact z
    have := paired_rule d p z (by omega) m.2
    omega
  have := bits x t; have := bits x j
  unfold front at m
  refine ⟨a,by omega,by omega,?_⟩
  rcases hit_cases x t v with z|z
  · exact z
  have h := J_shape f p z
  rw [← back_rot s t j] at h
  omega

theorem one_leak (d : Band L s t j α) (e : Six s t j a b c)
    {x : Box 6} (p : x∈L) :
    (1+bit x s)+(1+bit x t)+(1+bit x j)+small s t j x =
      4+2*core s t j x+leak s t j x+
        (if pairs x=5 then 1 else 0)+2*(if pairs x=6 then 1 else 0) := by
  have := back_cap e x; have := front_cap s t j x
  have m : pairs x=front s t j x+back s t j x := by
    rw [back_eq e,e.mass]
    unfold front; omega
  have y : (1+bit x s)+(1+bit x t)+(1+bit x j)=3+front s t j x := by
    unfold front; omega
  rw [y]
  unfold small core heavy rk Kestrel.mark leak
  rcases (show front s t j x=0 ∨ front s t j x=1 ∨ front s t j x=2 ∨
      front s t j x=3 by omega) with w|w|w|w
  · simp [w]; split <;> split <;> omega
  · simp [w]; split <;> split <;> omega
  · by_cases a : back s t j x=3
    · simp [m,w,a]
    have f : back s t j x<3 := by omega
    have g : pairs x<5 := by omega
    simp [w,f,show pairs x≠5 by omega,show pairs x≠6 by omega]
  have n := paired_rule d p (flag3 s t j x w).1 (by omega)
  rcases (show back s t j x=0 ∨ back s t j x=3 by omega) with b|b <;> simp [m,w,b]

theorem ledger (d : Band L s t j α) (e : Six s t j a b c) :
    depth L s+depth L t+depth L j+total L (small s t j) =
      4*L.length+2*total L (core s t j)+total L (leak s t j)+C L 5+2*C L 6 := by
  rw [← total_const L 4]
  simp only [depth_eq,C,← total_scale,← total_plus]
  exact Sora.same (fun _ p => one_leak d e p)

end Ternary.Killdeer
