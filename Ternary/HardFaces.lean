import Ternary.Faces
import Ternary.SlabSimple

/-! All protected four-dimensional faces can be removed at once.
A face perpendicular to i excludes every other orientation. -/
namespace Ternary.Active.Refine.Cascade
open Chart Lower
open scoped Classical
variable {d : Nat} {L : List (Box d)} {A : Fin d → Prop} {i j : Fin d}
  {x : Window d}

def Face (L : List (Box d)) (A : Fin d → Prop) (i : Fin d) (x : Window d) :=
  ¬A i ∧ ∀ y, (∀ j, A j ∨ j = i → axis y j = axis x j) →
    Y L A y = 1 ∧ ∃ u, Y L A (put y i u) = 0

theorem face_fixed (b : ¬A j) (ne : j ≠ i) (x : Window d) (u : Cut) :
    Face L A i (put x j u) ↔ Face L A i x := by
  have eq (y : Window d) :
      (∀ k, A k ∨ k = i → axis y k = axis (put x j u) k) ↔
      (∀ k, A k ∨ k = i → axis y k = axis x k) := by
    have t (k) (h : A k ∨ k = i) : axis (put x j u) k = axis x k :=
      axis_put_other _ _ _ _ (by rintro rfl; exact h.elim b ne)
    exact ⟨fun h k v => (h k v).trans (t k v),fun h k v => (h k v).trans (t k v).symm⟩
  simp only [Face,eq]

theorem face_at (h : Face L A i x) : Y L A x = 1 ∧ ∃ u, Y L A (put x i u) = 0 :=
  h.2 x (fun _ _ => rfl)

theorem face_unique (p : Face L A i x) (q : Face L A j x) : i = j := by
  apply Classical.byContradiction; intro ne
  obtain ⟨u,e⟩ := (face_at p).2
  have := (face_at ((face_fixed p.1 ne x u).mpr q)).1
  omega

noncomputable def facesAt (L : List (Box d)) (A : Fin d → Prop) (x : Window d) :=
  if ∃ i, Face L A i x then 1 else 0

noncomputable def difficult (L : List (Box d)) (A : Fin d → Prop) (x : Window d) :=
  mixed L A x - facesAt L A x

theorem face_partition (L : List (Box d)) (A : Fin d → Prop) (x : Window d) :
    facesAt L A x + 0 + difficult L A x = mixed L A x := by
  rw [Nat.add_zero,difficult]
  apply Nat.add_sub_of_le
  unfold facesAt
  split
  · next e =>
    obtain ⟨i,p⟩ := e
    obtain ⟨a,u,b⟩ := face_at p
    have z : mixed L A x ≠ 0 := by
      apply mixed_iff.mpr
      refine ⟨a,put x i u,fun k c => axis_put_other _ _ _ _ (by rintro rfl; exact p.1 c),?_⟩
      have := outside_odd (L:=L) (A:=A) (put x i u)
      omega
    omega
  omega

theorem face_cost (cov : Double L) (five : size A = 5)
    (sink : ∀ i j, ¬A i → A j → ¬changes L i j) :
    Invoice L 21 16 (facesAt L A) := by
  let f (i : Fin d) (x) := if Face L A i x then 1 else 0
  have s (x) : facesAt L A x = sumI (fun i => f i x) := by
    unfold facesAt; split
    · next e =>
      obtain ⟨i,p⟩ := e
      have h (j) : Face L A j x ↔ j=i := ⟨fun q => face_unique q p,by rintro rfl; exact p⟩
      simp only [f,h,sumI_delta]
    next e =>
      have z (i) : ¬Face L A i x := fun q => e ⟨i,q⟩
      simp only [f,z,ite_false,sumI_zero]
  rw [funext s]
  apply invoice_sum
  intro i
  by_cases a : A i
  · have z (x) : ¬ Face L A i x := fun p => p.1 a
    simp [Invoice,subtotal,f,z,census_const]
  apply slab_cost cov five sink a
  · intro x; unfold f; split
    · next p => exact Nat.le_of_eq (face_at p).1.symm
    omega
  · intro j b ne x u; simp only [f,face_fixed b ne]
  intro x e
  by_cases p : Face L A i x
  · exact (face_at p).2
  simp [f,p] at e

theorem difficult_stable (sink : ∀ i j, ¬A i → A j → ¬changes L i j) :
    Outer.Stable L (fun i => ¬A i) (difficult L A) := by
  have move (i) (b : ¬A i) (x) (o : field L i x % 2 = 1) (u) :
      (∃ j, Face L A j x) → ∃ j, Face L A j (put x i u) := by
    rintro ⟨j,p⟩
    by_cases e : i=j
    · subst j
      obtain ⟨y,v,z⟩ := face_at p
      have a : Y L A (put x i v) = 1 := by
        apply Y_eq.mpr
        rintro ⟨k,c,h⟩
        exact sink i k b c ⟨x,v,o,fun q => Y_eq.mp y ⟨k,c,q.symm.trans h⟩⟩
      omega
    exact ⟨j,(face_fixed b e _ _).mpr p⟩
  intro i x p u
  have a := p.1.1
  have g := p.1.2.1
  have eq : (∃ j, Face L A j (put x i u)) ↔ ∃ j, Face L A j x := by
    refine ⟨?_,move i a x g u⟩
    intro h
    have t := move i a (put x i u) (by rw [field_self]; exact g) (axis x i) h
    simpa only [put_twice,put_back] using t
  simp only [difficult,facesAt,eq,mixed,odd_stable sink (key_fixed L A) i a x g u]

theorem hard_share (cov : Double L) (five : size A = 5)
    (hw : ∀ i, A i → sumI (band L A i) ≤ 4)
    (sink : ∀ i j, ¬A i → A j → ¬changes L i j) :
    352*4^d + 77*census 1 1 (Y L A) + 33*census 1 1 (facesAt L A) ≤
      352*(2^d*L.length) + 109*census 1 1 (difficult L A) := by
  have t := faces (T:=fun _ => 0) cov five (fun i a => Nat.le_trans (hw i a) (by decide))
    (face_partition L A) (face_cost cov five sink)
    (by simp [Invoice,subtotal,census_const]) (difficult_stable sink)
  have z : census 1 1 (Outer.tax L A) = 0 := by
    rw [funext (Outer.tax_free cov hw),census_const,Nat.zero_mul]
  have v (x) : Key L A x + facesAt L A x + difficult L A x = Y L A x := by
    have a := face_partition L A x
    have := Nat.add_sub_of_le (key_sub L A x)
    unfold mixed remaining at a
    omega
  have e := congrArg (census 1 1) (funext v)
  rw [census_add,census_add] at e
  omega

/-- The controlling coordinate can depend on the exterior word. -/
def SingleControl (L : List (Box d)) (A : Fin d → Prop) :=
  ∀ x, mixed L A x ≠ 0 → ∃ i, ¬ A i ∧
    ∀ y z, (∀ k, A k → axis y k = axis x k) →
      (∀ k, A k → axis z k = axis x k) → axis y i = axis z i → Y L A y = Y L A z

theorem easy (sc : SingleControl L A) (x : Window d) : difficult L A x = 0 := by
  by_cases e : mixed L A x = 0
  · simp [difficult,e]
  obtain ⟨i,a,h⟩ := sc x e
  obtain ⟨v,z,out,g⟩ := mixed_iff.mp e
  have fi : Face L A i x := by
    refine ⟨a,?_⟩
    intro y q
    have xy (k) (b : A k) := q k (.inl b)
    refine ⟨(h y x xy (fun _ _ => rfl) (q i (.inr rfl))).trans v,axis z i,?_⟩
    have yz (k) (b : A k) : axis (put y i (axis z i)) k = axis x k :=
      (axis_put_other _ _ _ _ (by rintro rfl; exact a b)).trans (xy k b)
    rw [h _ z yz out (axis_put_self _ _ _),Y,g]
  have r : facesAt L A x = 1 := ite_eq_left ⟨i,fi⟩
  have := face_partition L A x
  have := mixed_sub L A x
  omega

theorem one_control (cov : Double L) (five : size A = 5)
    (hw : ∀ i, A i → sumI (band L A i) ≤ 4)
    (sink : ∀ i j, ¬A i → A j → ¬changes L i j) (sc : SingleControl L A) :
    32*4^d + 7*census 1 1 (Y L A) + 3*census 1 1 (mixed L A) ≤ 32*(2^d*L.length) := by
  have t := hard_share cov five hw sink
  have eq (x) : facesAt L A x = mixed L A x := by
    have := face_partition L A x
    rw [easy sc x] at this
    omega
  rw [funext eq,funext (easy sc),census_const,Nat.zero_mul] at t
  omega

end Ternary.Active.Refine.Cascade
