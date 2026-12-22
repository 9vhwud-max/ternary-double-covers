import Ternary.LimeHueSide

/-! A price strictly below nine from an all-pair coordinate. -/
namespace Ternary.LimeHue
open Lower Chart DawnMix CometCore CometInd HaloAxis KiteFace
set_option maxHeartbeats 2500000
variable {d : Nat} {A M : List (Box (d+1))}

private theorem table (T a b c x y z F X Y Z : Nat)
    (u : 2 ≤ a) (v : 2 ≤ b) (w : 2 ≤ c) (s : a+b+c=8)
    (ra : a+x=8) (rb : b+y=8) (rc : c+z=8)
    (fa : F ≤ T*a) (fb : F ≤ T*b) (fc : F ≤ T*c)
    (dx : 6*X ≤ T*(x*(x+1))) (dy : 6*Y ≤ T*(y*(y+1))) (dz : 6*Z ≤ T*(z*(z+1)))
    (sx : b=2 ∨ c=2 → 6*X + 4*T ≤ T*(x*(x+1)))
    (sy : a=2 ∨ c=2 → 6*Y + 4*T ≤ T*(y*(y+1)))
    (sz : a=2 ∨ b=2 → 6*Z + 4*T ≤ T*(z*(z+1))) :
    3*(F+(X+Y+Z)) ≤ 53*T := by
  have k : (a=2 ∧ b=2 ∧ c=4) ∨ (a=2 ∧ b=4 ∧ c=2) ∨ (a=4 ∧ b=2 ∧ c=2) ∨
      (a=2 ∧ b=3 ∧ c=3) ∨ (a=3 ∧ b=2 ∧ c=3) ∨ (a=3 ∧ b=3 ∧ c=2) := by omega
  have h : x=8-a := by omega
  have i : y=8-b := by omega
  have j : z=8-c := by omega
  subst x y z
  rcases k with h|h|h|h|h|h <;> obtain ⟨rfl,rfl,rfl⟩ := h <;> omega

theorem rate (lo : KiteCore.Local A M) (h : Mixed A M) (bad : A.length + M.length < 2^(d+1))
    (s : A.length=8) (i : Fin (d+1)) (all : ∀ b ∈ A, ∃ v, axis b i = .omitOne v) :
    3*CometCore.weight A ≤ 53*2^d := by
  have q := divide i all (fun _ => 1)
  simp only [total_const,Nat.one_mul,s] at q
  have k (j) := (KiteFace.width lo h bad i all j).1
  have m (j) := (complement i all j).trans s
  have f := freeHue h i all
  have r := side h i
  rw [splitWeight A i]
  unfold sum3
  refine table _ _ _ _ _ _ _ _ _ _ _ (k 0) (k 1) (k 2) q.symm
    (m 0) (m 1) (m 2) (f 0) (f 1) (f 2) (r 0) (r 1) (r 2) ?_ ?_ ?_
  all_goals
    rintro (e|e) <;> exact save lo h bad i all (by decide) e

theorem bound (lo : KiteCore.Local A M) (h : Mixed A M) (bad : A.length + M.length < 2^(d+1))
    (s : A.length=8) (i : Fin (d+1)) (all : ∀ b ∈ A, ∃ v, axis b i = .omitOne v) :
    CometCore.weight A < 9*2^(d+1) := by
  have := rate lo h bad s i all
  have := Nat.two_pow_pos d
  rw [Nat.pow_succ];omega

end Ternary.LimeHue
