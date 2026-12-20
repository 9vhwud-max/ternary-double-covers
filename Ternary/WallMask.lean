import Ternary.PairTheorem

/-! The exterior activity set is a binary subcube on each of the
four fibres. No fixed pair controls this table, and every proposed
protected face contains a line disjoint from the activity set. -/
namespace Ternary.Active.Refine.Cascade.Wall
open Chart Lower
open scoped Classical

def ext (i : Fin 6) := i = 0

def inside (x : Window 5) : Prop :=
  ∀ j, axis x j = some 0 ∨ axis x j = some 1

variable {L : List (Box 6)}
  (wall : ∀ (u : Cut) (x : Window 5), Y L ext (u,x) = 0 ↔ inside x)

private def base (x : Window 6) : Window 6 :=
  (x.1,some 0,some 0,some 0,some 0,some 0,())

private theorem agree (x : Window 6) (k : Fin 6) (a : ext k) : axis (base x) k = axis x k := by
  change k = 0 at a
  subst k
  rfl

private theorem spare (i j : Fin 6) : ∃ k, ¬ext k ∧ k ≠ i ∧ k ≠ j := by
  by_cases a : (1 : Fin 6) ≠ i ∧ (1 : Fin 6) ≠ j
  · exact ⟨1,by unfold ext; decide,a⟩
  by_cases b : (2 : Fin 6) ≠ i ∧ (2 : Fin 6) ≠ j
  · exact ⟨2,by unfold ext; decide,b⟩
  exact ⟨3,by unfold ext; decide,by omega⟩

include wall

private theorem base_zero (x : Window 6) : Y L ext (base x) = 0 :=
  (wall x.1 _).mpr (by unfold inside; decide)

private theorem no_star (x : Window 6) (h : Y L ext x = 0) (k : Fin 6) (a : ¬ext k) :
    axis x k ≠ none := by
  have v := (wall x.1 x.2).mp h
  cases k using Fin.cases with
  | zero => exact False.elim (a rfl)
  | succ j =>
    change axis x.2 j ≠ none
    rcases v j with e|e <;> rw [e] <;> decide

theorem mixed_all : mixed L ext = Y L ext := by
  funext x
  have h : Key L ext x = 0 := by
    apply ite_eq_right
    intro p
    have e := p (base x) (agree x)
    have := outside_odd (L:=L) (A:=ext) (base x)
    have := base_zero wall x
    omega
  simp only [mixed,remaining,h,Nat.sub_zero]

theorem no_face (x : Window 6) (i : Fin 6) : ¬Face L ext i x := by
  intro f
  obtain ⟨k,a,b,_⟩ := spare i i
  obtain ⟨u,p⟩ := (face_at ((face_fixed a b x none).mpr f)).2
  apply no_star wall _ p k a
  rw [axis_put_other _ _ _ _ b.symm,axis_put_self]

theorem hard_all : difficult L ext = Y L ext := by
  funext x
  have e : facesAt L ext x = 0 := ite_eq_right fun ⟨i,h⟩ => no_face wall x i h
  rw [difficult,mixed_all wall,e,Nat.sub_zero]

theorem no_pair (x : Window 6) : ¬Pair.Control L ext x := by
  rintro ⟨i,j,_,_,_,p⟩
  obtain ⟨k,a,b,c⟩ := spare i j
  have eq (t) (h : ext t) : axis (put (base x) k none) t = axis x t :=
    (axis_put_other _ _ _ _ (by rintro rfl; contradiction)).trans (agree x t h)
  have e := p _ _ eq (agree x) (axis_put_other _ _ _ _ b) (axis_put_other _ _ _ _ c)
  exact no_star wall _ (e.trans (base_zero wall x)) k a (axis_put_self _ _ _)

theorem rest_all : Pair.rest L ext = Y L ext := by
  funext x
  rw [Pair.rest,ite_eq_right (no_pair wall x),mixed_all wall]

omit wall in
private theorem cube_count (d : Nat) :
    census 1 1 (fun x : Window d => if ∀ i, axis x i = some 0 ∨ axis x i = some 1
      then 1 else 0) = 2^d := by
  induction d with
  | zero => simp [census]
  | succ n ih =>
    have e (v : Cut) (y : Window n) :
        (∀ i : Fin (n+1), axis (n:=n+1) (α:=Cut) (v,y) i = some 0 ∨ axis (n:=n+1) (α:=Cut) (v,y) i = some 1) ↔
        (v = some 0 ∨ v = some 1) ∧ ∀ j, axis y j = some 0 ∨ axis y j = some 1 := by
      constructor
      · exact fun h => ⟨h 0,fun j => h j.succ⟩
      rintro ⟨a,b⟩ i
      cases i using Fin.cases with
      | zero => exact a
      | succ j => exact b j
    rw [census]
    simp [e,census_add,ih,Nat.pow_succ,Nat.mul_two]

omit wall in
private theorem all_four {d : Nat} (f : Window d → Nat) :
    census 1 1 (fun x : Window (d+1) => f x.2) = 4 * census 1 1 f := by
  rw [census]
  simp only [Nat.one_mul,census_add]
  omega

theorem volume : census 1 1 (Y L ext) = 3968 := by
  let F (x : Window 5) := if ∀ i, axis x i = some 0 ∨ axis x i = some 1 then 1 else 0
  have part (x : Window 6) : Y L ext x + F x.2 = 1 := by
    have b := outside_odd (L:=L) (A:=ext) x
    have p : Y L ext x = 0 ↔ inside x.2 := wall x.1 x.2
    unfold F
    unfold inside at p
    split
    · rename_i h
      rw [p.mpr h]
    rename_i h
    have q := mt p.mp h
    omega
  have e := congrArg (census 1 1) (funext part)
  have c : census 1 1 F = 2^5 := cube_count 5
  rw [census_add,all_four F,c,census_const] at e
  exact Nat.add_right_cancel (show census 1 1 (Y L ext) + 128 = 3968 + 128 from e)

end Ternary.Active.Refine.Cascade.Wall
