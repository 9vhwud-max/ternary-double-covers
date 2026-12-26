import Ternary.KittiwakeBound

/-! Two transverse directions displaying at least three symbols. -/
namespace Ternary.Kittiwake
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}


theorem binary_width (a b : Cut) :
    width (fun t => t=a ∨ t=b) ≤ 2 := by
  have g (v : Cut) :
      (if v=a ∨ v=b then 1 else 0 : Nat) ≤
      (if v=a then 1 else 0)+(if v=b then 1 else 0) := by
    split <;> split <;> split <;> grind
  have z (x : Cut) : Greylag.four (fun v => if v=x then 1 else 0) = 1 := by
    cases x with
    | none => decide
    | some x => revert x;decide
  have e := four_mono g
  rw [four_add,z,z] at e
  refine Nat.le_trans ?_ e
  unfold width
  apply Greylag.four_mono
  intro v
  by_cases h : v=a ∨ v=b <;> simp [h]

variable {S : Fin d → Prop} {i : Fin d}

theorem diagonal : width (display A M i i) ≤ 2 := by
  apply Nat.le_trans _ (binary_width none none)
  apply width_le
  rintro u ⟨x,h,e⟩
  exact .inl (e.symm.trans h.1)

theorem two_if_one (k : Fin d)
    (r : ∀ j, S j → j≠k → width (display A M i j) ≤ 2) : Two A M S i := by
  let T (a b : Cut) (j : Fin d) : Cut → Prop :=
    if j=k then (fun t => t=a ∨ t=b) else display A M i j
  have e (a b j) (h : S j) : width (T a b j) ≤ 2 := by
    by_cases q : j=k
    · simpa only [T,ite_eq_left q] using binary_width a b
    simpa only [T,ite_eq_right q] using r _ h q
  refine ⟨T none (some 0),T (some 1) (some 2),fun j t => ⟨e _ _ _ t,e _ _ _ t⟩,?_⟩
  intro x h
  have u (a b : Cut) (p : axis x k=a ∨ axis x k=b) : fitsOn S (T a b) x := by
    intro j _
    unfold T
    split
    · next y => subst j;exact p
    exact ⟨x,h,rfl⟩
  have m : ∀ w : Cut, (w=none ∨ w=some 0) ∨ (w=some 1 ∨ w=some 2) := by
    intro w
    cases w with
    | none => decide
    | some u => revert u;decide
  exact (m (axis x k)).imp (u _ _) (u _ _)

/-- Two different axes in the same obstruction must each display at
least three symbols for the given source family. -/
theorem two_wide (o : Obstructs A M S) (h : S i) :
    ∃ j k, S j ∧ S k ∧ j≠i ∧ k≠i ∧ j≠k ∧
      2 < width (display A M i j) ∧ 2 < width (display A M i k) := by
  have g (l : Fin d) : ∃ j, S j ∧ j≠l ∧ 2 < width (display A M i j) := by
    apply Classical.byContradiction;intro b
    exact o.2.2 i h (two_if_one l fun j t a => Nat.le_of_not_gt fun r => b ⟨j,t,a,r⟩)
  obtain ⟨j,t,b,y⟩ := g i
  obtain ⟨k,w,n,z⟩ := g j
  exact ⟨j,k,t,w,b,fun e => Nat.not_le_of_lt z (e ▸ diagonal),Ne.symm n,y,z⟩

end Ternary.Kittiwake
