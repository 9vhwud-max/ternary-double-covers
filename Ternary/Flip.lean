import Ternary.Charging

/-! The letter-switch involution at a pair side, fixing the missing letter. -/
namespace Ternary.Chart
open Lower
variable {d : Nat}

def switch : Side → Cut → Cut
  | .omitOne a, some v => some ⟨(6-a.val-v.val)%3, by omega⟩
  | _, v => v

def flip (b : Box d) (c : Window d) (i : Fin d) :=
  put c i (switch (axis b i) (axis c i))

theorem axis_put_self (c : Window d) (i : Fin d) (v : Cut) :
    axis (put c i v) i = v := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact ih c.2 j

theorem axis_put_other (c : Window d) (i j : Fin d) (v : Cut) (h : i ≠ j) :
    axis (put c i v) j = axis c j := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    cases i using Fin.cases <;> cases j using Fin.cases
    · contradiction
    · rfl
    · rfl
    · exact ih c.2 _ _ (fun e => h (congrArg Fin.succ e))

theorem put_twice (c : Window d) (i : Fin d) (v w : Cut) :
    put (put c i v) i w = put c i w := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact congrArg (fun t : Window n => (c.1,t)) (ih c.2 j)

theorem put_back (c : Window d) (i : Fin d) : put c i (axis c i) = c := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact congrArg (fun t : Window n => (c.1,t)) (ih c.2 j)

theorem put_comm (c : Window d) (i j : Fin d) (v w : Cut) (h : i ≠ j) :
    put (put c i v) j w = put (put c j w) i v := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases <;> cases j using Fin.cases
    · contradiction
    · rfl
    · rfl
    · exact congrArg (fun t : Window n => (c.1,t))
        (ih c.2 _ _ (fun e => h (congrArg Fin.succ e)))

theorem flip_comm (b : Box d) (c : Window d) (i j : Fin d) :
    flip b (flip b c i) j = flip b (flip b c j) i := by
  by_cases h : i = j
  · subst j; rfl
  · unfold flip
    rw [axis_put_other _ i j _ h, axis_put_other _ j i _ (Ne.symm h), put_comm _ i j _ _ h]

theorem switch_back (s : Side) (v : Cut) : switch s (switch s v) = v := by
  cases s with
  | one _ => rfl
  | omitOne a => cases v with
    | none => rfl
    | some u => revert a u; decide

theorem flip_back (b : Box d) (c : Window d) (i : Fin d) :
    flip b (flip b c i) i = c := by
  unfold flip
  rw [axis_put_self, switch_back, put_twice, put_back]

theorem vol_flip (b : Box d) (c : Window d) (i : Fin d) : vol (flip b c i) b = vol c b := by
  have aux (s : Side) (v : Cut) : overlap (switch s v) s = overlap v s := by
    cases s with
    | one _ => rfl
    | omitOne a => cases v with
      | none => rfl
      | some u => revert a u; decide
  induction d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact congrArg (· * vol c.2 b.2) (aux b.1 c.1)
    | succ j => exact congrArg (overlap c.1 b.1 * ·) (ih b.2 c.2 j)

end Ternary.Chart
