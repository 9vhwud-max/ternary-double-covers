import Ternary.PairRows

/-! Pick one controlling pair for each mixed fibre where one exists.
The choice depends on the fibre predicate, not on its representative. -/
namespace Ternary.Active.Refine.Cascade.Pair
open Chart Lower
open scoped Classical
variable {d : Nat} {L : List (Box d)} {A : Fin d → Prop}
    {i j : Fin d} {x : Window d}

def Control (L : List (Box d)) (A : Fin d → Prop) (x : Window d) : Prop :=
  ∃ i j, ¬A i ∧ ¬A j ∧ i ≠ j ∧
    ∀ y z, (∀ k, A k → axis y k = axis x k) → (∀ k, A k → axis z k = axis x k) →
      axis y i = axis z i → axis y j = axis z j → Y L A y = Y L A z

private def fibre (A : Fin d → Prop) (x y : Window d) :=
  ∀ k, A k → axis y k = axis x k

private def fits (L : List (Box d)) (A : Fin d → Prop) (F : Window d → Prop)
    (p : Fin d × Fin d) : Prop :=
  ¬A p.1 ∧ ¬A p.2 ∧ p.1 ≠ p.2 ∧
  ∀ y z, F y → F z → axis y p.1 = axis z p.1 → axis y p.2 = axis z p.2 →
    Y L A y = Y L A z

private def available (L : List (Box d)) (A : Fin d → Prop) (F : Window d → Prop)
    (p : Fin d × Fin d) : Prop :=
  fits L A F p ∧ (∃ y, F y ∧ Y L A y = 0) ∧ ∃ z, F z ∧ Y L A z = 1

private noncomputable def choosePair (L : List (Box d)) (A : Fin d → Prop)
    (F : Window d → Prop) : Option (Fin d × Fin d) :=
  if e : ∃ p, available L A F p then some (Classical.choose e) else none

noncomputable def H (L : List (Box d)) (A : Fin d → Prop)
    (i j : Fin d) (x : Window d) : Nat :=
  if choosePair L A (fibre A x) = some (i,j) then 1 else 0

private theorem member_H (p : H L A i j x ≠ 0) : available L A (fibre A x) (i,j) := by
  have e : choosePair L A (fibre A x) = some (i,j) := by
    unfold H at p
    split at p
    · assumption
    contradiction
  unfold choosePair at e
  split at e
  · rename_i h
    rw [←Option.some.inj e]
    exact Classical.choose_spec h
  contradiction

theorem axes_of_H (p : H L A i j x ≠ 0) : ¬A i ∧ ¬A j ∧ i ≠ j := by
  obtain ⟨⟨a,b,n,_⟩,_⟩ := member_H p
  exact ⟨a,b,n⟩

private theorem fibre_move (A : Fin d → Prop) (k : Fin d) (a : ¬A k)
    (x : Window d) (u : Cut) : fibre A x (put x k u) := by
  intro t b
  exact axis_put_other x k t u (by rintro rfl; contradiction)

private theorem fibre_eq (A : Fin d → Prop) (k : Fin d) (a : ¬A k)
    (x : Window d) (u : Cut) : fibre A (put x k u) = fibre A x := by
  funext y
  apply propext
  have h := fibre_move A k a x u
  exact ⟨fun e t b => (e t b).trans (h t b),fun e t b => (e t b).trans (h t b).symm⟩

theorem frame_H (L : List (Box d)) (A : Fin d → Prop) (i j : Fin d) :
    Frame L A (H L A i j) i j := by
  refine ⟨?_,?_,?_,?_⟩
  · intro y; unfold H; split <;> omega
  · intro k a y u; rw [H,H,fibre_eq A k a]
  · intro k a ki kj y p u
    have h := (member_H p).1.2.2.2
    exact h _ _ (fibre_move A k a y u) (fun _ _ => rfl)
      (axis_put_other y k i u ki) (axis_put_other y k j u kj)
  intro y p
  obtain ⟨⟨a,b,n,h⟩,⟨z,e,t⟩,_⟩ := member_H p
  change i ≠ j at n
  let u := axis z i
  let v := axis z j
  have q : fibre A y (put (put y i u) j v) := fun k c =>
    (fibre_move A j b (put y i u) v k c).trans (fibre_move A i a y u k c)
  refine ⟨u,v,(h _ _ q e ?_ ?_).trans t⟩
  · exact (axis_put_other _ _ _ _ n.symm).trans (axis_put_self y i u)
  exact axis_put_self _ j v

private theorem controlled : Control L A x ↔ ∃ p, fits L A (fibre A x) p := by
  constructor
  · rintro ⟨i,j,e⟩; exact ⟨(i,j),e⟩
  rintro ⟨⟨i,j⟩,e⟩; exact ⟨i,j,e⟩

theorem sum_H (L : List (Box d)) (A : Fin d → Prop) (x : Window d) :
    sumI (fun i => sumI (fun j => H L A i j x * Y L A x)) =
      if Control L A x then mixed L A x else 0 := by
  have part : mixed L A x ≤ Y L A x := mixed_sub L A x
  have bin := outside_odd (L:=L) (A:=A) x
  by_cases q : ∃ p, available L A (fibre A x) p
  · have e : choosePair L A (fibre A x) = some (Classical.choose q) := dite_eq_left q
    have v := Classical.choose_spec q
    have c := controlled.mpr ⟨_,v.1⟩
    obtain ⟨y,b,r⟩ := v.2.1
    have m : mixed L A x = Y L A x := by
      by_cases a : Y L A x = 0
      · omega
      have h : mixed L A x ≠ 0 := by
        have := outside_odd (L:=L) (A:=A) y
        exact mixed_iff.mpr ⟨by omega,y,b,by omega⟩
      omega
    obtain ⟨i,j,s⟩ : ∃ i j, choosePair L A (fibre A x) = some (i,j) :=
      ⟨(Classical.choose q).1,(Classical.choose q).2,e⟩
    have inner (k) : sumI (fun t => H L A k t x * Y L A x) =
        Y L A x * (if k=i then 1 else 0) := by
      by_cases p : k=i
      · subst k
        have g (t) : H L A i t x * Y L A x = Y L A x * (if t=j then 1 else 0) := by
          by_cases a : t=j
          · simp [a,H,s]
          simp [H,s,a,Ne.symm a]
        rw [funext g,sumI_mul,sumI_delta,ite_eq_left rfl]
      simp [H,s,p,Ne.symm p,sumI_zero]
    simp only [inner,sumI_mul,sumI_delta,Nat.mul_one,ite_eq_left c,m]
  have e : choosePair L A (fibre A x) = none := dite_eq_right q
  have z : (if Control L A x then mixed L A x else 0) = 0 := by
    split
    · rename_i c
      apply Classical.byContradiction; intro p
      obtain ⟨a,y,b,v⟩ := mixed_iff.mp p
      obtain ⟨r,h⟩ := controlled.mp c
      exact q ⟨r,h,⟨y,b,by rw [Y,v]⟩,x,fun _ _ => rfl,a⟩
    rfl
  rw [z]
  simp [H,e,sumI_zero]

theorem uncontrolled_stable (sink : ∀ i j, ¬A i → A j → ¬ changes L i j) :
    Outer.Stable L (fun i => ¬A i) (fun x => if Control L A x then 0 else mixed L A x) := by
  intro i x p u
  have e : Control L A (put x i u) ↔ Control L A x := by
    rw [controlled,controlled,fibre_eq A i p.1.1]
  simp only [e,mixed,odd_stable sink (key_fixed L A) i p.1.1 x p.1.2.1 u]

end Ternary.Active.Refine.Cascade.Pair
