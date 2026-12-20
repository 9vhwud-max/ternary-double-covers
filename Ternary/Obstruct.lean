import Ternary.Pack

/-! The abstract Pack predicate allows an arbitrary tile of sufficient
price. Distinguish it from the supply of actual clean and paired tiles. -/
namespace Ternary.Active.Refine.Cascade.Obstruct
open Chart Lower Relax Pack
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat} {A : Fin d → Prop}

def ExistsPacking (L : List (Box d)) :=
  ∃ (n b : Nat) (F : Fin n → Window d → Nat) (R : Window d → Nat),
    0 < b ∧ (∀ t, Tile L (F t)) ∧ Covers F R b ∧
    ∀ x, count L x = 0 → ¬Two L x → R x = 0

theorem abstract_iff (cov : Double L) (w : Five L) :
    ExistsPacking L ↔ 33*2^d ≤ 32*L.length := by
  constructor
  · rintro ⟨_,_,_,_,b,f,c,h⟩
    exact lone_cover cov w b f c h
  intro b
  refine ⟨1,1,fun _ _ => 1,fun _ => 0,by decide,fun _ => ⟨fun _ _ _ _ _ => rfl,?_⟩,
    fun _ => rfl,fun _ _ _ => rfl⟩
  unfold Invoice subtotal
  simp only [census_const,Nat.one_mul,census_count]
  have e := Nat.mul_le_mul_left (2^d) b
  rwa [Nat.mul_left_comm,Nat.mul_left_comm _ 32,←Nat.mul_pow,show 2*2=4 by decide] at e

/-- Four essential transverse coordinates for every parity field.
These witnesses need not be changes along odd lines. -/
def Dense (L : List (Box d)) :=
  ∀ k i j t : Fin d, ∃ r : Fin d, r ≠ k ∧ r ≠ i ∧ r ≠ j ∧ r ≠ t ∧
    ∃ x u, field L k (put x r u) % 2 ≠ field L k x % 2

/-- More generous than either of the geometric constructors: the
control set can have three axes and we do not ask for shielding. -/
def Thin (L : List (Box d)) (A : Fin d → Prop) (K : Window d → Nat) :=
  ∃ (H : Window d → Nat) (i j t : Fin d),
    (∀ x, K x ≠ 0 → H x ≠ 0) ∧
    (∀ r, ¬A r → ∀ x u, H (put x r u) = H x) ∧
    ∀ r, ¬A r → r ≠ i → r ≠ j → r ≠ t → ∀ x, H x ≠ 0 →
      ∀ u, Y L A (put x r u) = Y L A x

theorem thin_clean (pos : 0 < d) (sub : ∀ x, K x ≤ Y L A x)
    (fixed : ∀ i, ¬A i → ∀ x u, K (put x i u) = K x) : Thin L A K := by
  let i : Fin d := ⟨0,pos⟩
  refine ⟨K,i,i,i,fun _ h => h,fixed,?_⟩
  intro r a _ _ _ x p u
  have g := sub (put x r u)
  rw [fixed r a] at g
  have := sub x
  have := outside_odd (L:=L) (A:=A) x
  have := outside_odd (L:=L) (A:=A) (put x r u)
  omega

theorem thin_paired {H : Window d → Nat} {i j : Fin d} (f : Pair.Frame L A H i j) :
    Thin L A (fun x => H x * Y L A x) := by
  refine ⟨H,i,j,j,fun x p h => p (by simp [h]),f.same,?_⟩
  exact fun r a b c _ => f.fixed r a b c

private theorem sum_ones (d : Nat) : sumI (fun _ : Fin d => 1) = d := by
  induction d with
  | zero => rfl
  | succ n ih => rw [sumI,ih,Nat.add_comm]

private theorem singleton (sz : size A + 1 = d) : ∃ k, ∀ j, A j ↔ j=k := by
  let f (i : Fin d) := if A i then 1 else 0
  have z : sumI f = 1 := by
    have p (i) : (if ¬A i then 1 else 0) + f i = 1 := by
      by_cases a : A i <;> simp [f,a]
    have h := congrArg sumI (funext p)
    rw [sumI_add,sum_ones] at h
    unfold size at sz
    omega
  have p : ∃ k, A k := by
    apply Classical.byContradiction
    intro no
    have e (i) : f i = 0 := ite_eq_right (fun a => no ⟨i,a⟩)
    rw [funext e,sumI_zero] at z
    contradiction
  obtain ⟨k,a⟩ := p
  refine ⟨k,fun j => ⟨fun b => ?_,fun h => h.symm ▸ a⟩⟩
  apply Classical.byContradiction
  intro ne
  have m (r) : (if r=k then 1 else 0) + (if r=j then 1 else 0) ≤ f r := by
    by_cases u : r=k
    · subst r; simp [f,a,Ne.symm ne]
    by_cases v : r=j
    · subst r; simp [f,b,ne]
    simp [u,v]
  have h := sumI_mono m
  rw [sumI_add,sumI_delta,sumI_delta,z] at h
  omega

private theorem constant {H : Window d → Nat}
    (same : ∀ i, ¬A i → ∀ x u, H (put x i u) = H x)
    (x y : Window d) (agree : ∀ k, A k → axis x k = axis y k) : H x = H y := by
  induction d with
  | zero => rfl
  | succ n ih =>
    obtain ⟨v,x⟩ := x
    obtain ⟨w,y⟩ := y
    have e : H (v,x) = H (w,x) := by
      by_cases a : A 0
      · have h : v=w := agree 0 a
        rw [h]
      exact (same 0 a (v,x) w).symm
    rw [e]
    exact ih (A:=fun i => A i.succ) (H:=fun z => H (w,z))
      (fun i a z u => same i.succ a (w,z) u) x y (fun i => agree i.succ)

private theorem parity {k : Fin d} (p : ∀ j, A j ↔ j=k) (x : Window d) :
    Y L A x + field L k x % 2 = 1 := by
  have e : (∃ i, A i ∧ field L i x % 2 = 1) ↔ field L k x % 2 = 1 := by
    constructor
    · rintro ⟨i,a,h⟩
      rwa [(p i).mp a] at h
    exact fun h => ⟨k,(p k).mpr rfl,h⟩
  simp only [Y,active,e]
  split <;> omega

theorem collapse (rich : Dense L) (sz : size A + 1 = d) (h : Thin L A K) :
    K = fun _ => 0 := by
  obtain ⟨k,p⟩ := singleton sz
  obtain ⟨H,i,j,t,sub,same,fixed⟩ := h
  obtain ⟨r,rk,ri,rj,rt,x,u,flip⟩ := rich k i j t
  funext y
  apply Classical.byContradiction
  intro a
  let v := axis y k
  have e : H (put x k v) = H y := by
    apply constant same
    intro l b
    rw [(p l).mp b,axis_put_self]
  have change := fixed r (fun b => rk ((p r).mp b)) ri rj rt (put x k v)
    (by rw [e]; exact sub _ a) u
  rw [put_comm x k r v u rk.symm] at change
  have b := parity (L:=L) p (put (put x r u) k v)
  have c := parity (L:=L) p (put x k v)
  rw [field_self] at b c
  exact flip (by omega)

/-- A constructive packing may use a different cut for every summand. -/
def FromCuts (L : List (Box d)) :=
  ∃ (n b : Nat) (F : Fin n → Window d → Nat) (R : Window d → Nat),
    0 < b ∧ (∀ t, ∃ A, size A = 5 ∧ Thin L A (F t)) ∧ Covers F R b ∧
    ∀ x, count L x = 0 → ¬Two L x → R x = 0

theorem no_packing {M : List (Box 6)} (rich : Dense M)
    (hole : ∃ x, count M x = 0 ∧ ¬Two M x) : ¬FromCuts M := by
  rintro ⟨n,b,F,R,pos,g,cov,endpt⟩
  obtain ⟨x,z,p⟩ := hole
  have e (t) : F t x = 0 := by
    obtain ⟨A,s,h⟩ := g t
    rw [collapse rich (by rw [s]) h]
  have m := cov x
  rw [funext e,sumI_zero,endpt x z p] at m
  omega

end Ternary.Active.Refine.Cascade.Obstruct
