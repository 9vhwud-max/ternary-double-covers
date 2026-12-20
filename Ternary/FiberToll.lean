import Ternary.FullFiber
import Ternary.OffsetClearing

/-! Each pure hole needs a witness in its component fibre: either
a heavy position or a hole not owning a pure strained line. -/
namespace Ternary.Active.Refine.Foot.Offset
open Lower Chart
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i : Fin d} {x : Window d}

noncomputable def unpaid (L : List (Box d)) (x : Window d) :=
  if count L x = 0 ∧ ¬ ∃ i, pure L i x then 1 else 0
def heavy (L : List (Box d)) (x : Window d) := if 2 < count L x then 1 else 0

private theorem fubini {n m : Nat} (f : Window n → Window m → Nat) :
    census 1 1 (fun x => census 1 1 (f x)) =
      census 1 1 (fun y => census 1 1 (fun x => f x y)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have row (g : Window (n+1) → Nat) :
        census 1 1 g = census 1 1 (d:=n) (fun x =>
          g (none,x) + (g (some 0,x)+g (some 1,x)+g (some 2,x))) := by
      rw [census]; simp only [Nat.one_mul]
    simp only [row,census_add]
    rw [ih (fun x => f (none,x)),ih (fun x => f (some 0,x)),
      ih (fun x => f (some 1,x)),ih (fun x => f (some 2,x))]

private def near (L : List (Box d)) (i : Fin d) (x y : Window d) : Prop :=
  ∀ j, component L i j = 0 → axis x j = axis y j

theorem witness (h : Double L) (w : Five L) (p : pure L i x) :
    ∃ y, near L i x y ∧ 0 < unpaid L y + heavy L y := by
  apply Classical.byContradiction; intro no
  let K := near L i x
  have closed : ∀ {y j}, K y → rank L j = rank L i → ∀ u, K (put y j u) := by
    intro y j k e u t b
    have ne : j ≠ t := by
      intro s; subst t
      have : component L i j = 1 := ite_eq_left (same_component e.symm)
      omega
    rw [axis_put_other _ _ _ _ ne]
    exact k t b
  have no_bad (y) (k : K y) : unpaid L y + heavy L y = 0 :=
    Nat.eq_zero_of_not_pos (fun e => no ⟨y,k,e⟩)
  have light {y} (k : K y) : count L y ≤ 2 := by
    have e := no_bad y k
    unfold heavy at e; split at e <;> omega
  have pure_all {y j} (k : K y) (e : rank L j = rank L i) (s : serves L j y) :
      pure L j (put y j none) := by
    obtain ⟨u,z⟩ := s.2
    obtain ⟨t,m⟩ : ∃ t, pure L t (put y j u) := by
      apply Classical.byContradiction; intro d
      have r := no_bad _ (closed k e u)
      simp [unpaid,z,d] at r
    have jt := m.2.2 j (keep s u).1.1
    subst t
    have un := (axis_put_self y j u).symm.trans m.2.1
    subst u; exact m
  exact empty_fiber h w _ K closed light pure_all (x:=x) (fun _ _ => rfl) rfl p.1.1

private theorem per_axis (h : Double L) (w : Five L) (i : Fin d) :
    census 1 1 (pureFlag L i) ≤ 1024 * census 1 1 (fun y => unpaid L y + heavy L y) := by
  let G (x y : Window d) := (unpaid L y + heavy L y) * (if near L i x y then 1 else 0)
  have row (x) : pureFlag L i x ≤ census 1 1 (G x) := by
    by_cases p : pure L i x
    · obtain ⟨y,k,o⟩ := witness h w p
      apply Nat.le_trans _ (point_lower _ y)
      simp [pureFlag,p,G,k]; omega
    simp [pureFlag,p]
  have col (y) : census 1 1 (fun x => G x y) ≤ 1024*(unpaid L y + heavy L y) := by
    have k := size_bound (component L i) y (fun x => if near L i x y then 1 else 0)
      (fun x => by split <;> omega) (fun x e => by
        by_cases q : near L i x y
        · exact q
        simp [q] at e)
    have t : 4^sumI (component L i) ≤ 1024 :=
      Nat.pow_le_pow_right (show 0<4 by decide) (show sumI (component L i) ≤ 5 from w i)
    unfold G; rw [census_mul,Nat.mul_comm 1024]
    exact Nat.mul_le_mul_left _ (Nat.le_trans k t)
  have p := census_mono 1 1 row
  rw [fubini G] at p
  have q := census_mono 1 1 col
  rw [census_mul] at q
  exact Nat.le_trans p q

private theorem constant (n c : Nat) : sumI (fun _ : Fin n => c) = n*c := by
  induction n with
  | zero => exact (Nat.zero_mul _).symm
  | succ n ih => rw [sumI,ih,Nat.succ_mul,Nat.add_comm]

theorem witness_count (h : Double L) (w : Five L) :
    holes L ≤ census 1 1 (unpaid L) + d * (1024 * (census 1 1 (unpaid L) + census 1 1 (heavy L))) := by
  have bound (x) : emptyAt L x ≤ unpaid L x + sumI (fun i => pureFlag L i x) := by
    by_cases v : ∃ i, pure L i x
    · obtain ⟨i,p⟩ := v
      have u := sumI_ge (fun i => pureFlag L i x) i
      rw [show pureFlag L i x = 1 from ite_eq_left p] at u
      unfold emptyAt; split <;> omega
    simp [unpaid,v,emptyAt]
  have q := census_mono 1 1 bound
  rw [census_add,census_sumI 1 1 (pureFlag L)] at q
  have r := sumI_mono (per_axis h w)
  rw [constant,census_add] at r
  exact Nat.le_trans q (Nat.add_le_add_left r _)

end Ternary.Active.Refine.Foot.Offset
