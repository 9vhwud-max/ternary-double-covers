import Ternary.MixedFiberFlags

/-! The untrimmed mask includes exactly the union of the triangles.
Its hole directions are unique; positive points have degree two to four. -/
namespace Ternary.Active.Refine.Foot.Mixed
open Chart Lower SupportCode
attribute [local instance] eachCut

def degreeOf (f : Window 5 → Nat) (x : Window 5) :=
  sumI (fun j : Fin 5 => if allAt j f x = 6 then 1 else 0)

def agrees (x : Window 5) (n : Nat) : Bool :=
  if P x then (2 ≤ n && n ≤ 4)
  else if U x then n == 1
  else n == 0

set_option maxHeartbeats 4000000 in
private theorem lookup (x : Window 5) : agrees x (degreeOf (count B) x) = true := by
  suffices ∀ a b c d e : Cut, agrees (a,b,c,d,e,()) (sumI (fun i => flag i (a,b,c,d,e,()))) = true by
    simp only [degreeOf,←flag_eq]
    exact every (fun x => agrees x (sumI (fun i => flag i x)) = true) this x
  intro a; cases a with
  | none => decide +kernel
  | some u =>
    rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;> decide +kernel

theorem profile (x : Window 5) :
    (mask P x = 1 → 2 ≤ degreeOf (count B) x ∧ degreeOf (count B) x ≤ 4) ∧
    (mask P x = 0 → degreeOf (count B) x = mask U x) := by
  have e := lookup x
  unfold agrees at e
  cases hp : P x <;> cases hu : U x <;> simp [mask,hp,hu] at e ⊢ <;> exact e

theorem member (x : Window 5) (j : Fin 5) (e : allAt j (count B) x = 6) : mask U x = 1 := by
  have h := sumI_ge (fun i : Fin 5 => if allAt i (count B) x = 6 then 1 else 0) j
  change (if allAt j (count B) x = 6 then 1 else 0) ≤ degreeOf (count B) x at h
  rw [ite_eq_left e] at h
  have := (profile x).2
  have := (nesting x).1; have := (nesting x).2
  have cap : mask U x ≤ 1 := by unfold mask; cases U x <;> decide
  omega

theorem wholeLine (x : Window 5) (j : Fin 5) :
    Triangle B (mask U) x j ↔ allAt j (count B) x = 6 := by
  refine ⟨fun s => s.2,fun e => ⟨fun t => member _ j ?_,e⟩⟩
  simpa only [allAt,sum4,sum3,put_twice] using e

theorem exactMask (x : Window 5) :
    mask U x = 1 ↔ ∃ j, allAt j (count B) x = 6 :=
  ⟨fun h => (trianglesU x h).imp (fun _ p => p.2),fun ⟨j,e⟩ => member x j e⟩

def holes (j : Fin 5) := census 1 1 (fun x =>
  if count B x = 0 ∧ allAt j (count B) x = 6 then 1 else 0)

set_option maxHeartbeats 2000000 in
theorem directions :
    holes 0 = 60 ∧ holes 1 = 36 ∧ holes 2 = 60 ∧ holes 3 = 60 ∧ holes 4 = 36 := by
  have eq (j : Fin 5) : holes j = census 1 1 (fun x => if fast x=0 then flag j x else 0) := by
    apply congrArg (census 1 1)
    funext x
    rw [flag_eq,count_eq]
    by_cases h : fast x = 0 <;> simp [h]
  simp only [eq]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

end Ternary.Active.Refine.Foot.Mixed
