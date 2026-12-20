import Ternary.CarrierIslands

/-! A charged positive point determines two physical carriers. They split
all productive directions, and at least three of these are pair sides
on both boxes with a third completing occurrence, one per axis. -/
namespace Ternary.Active.Refine.Foot.Offset.Carrier
open Lower Chart SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i : Fin d} {x : Window d}
  {K : Window d → Nat}

variable {b c : Box d}

def atPoint (L : List (Box d)) (x : Window d) :=
  L.filter (fun b => decide (oddHit x b = 1))

theorem point_size (L : List (Box d)) (x : Window d) :
    (atPoint L x).length = count L x := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    change (atPoint (b::L) x).length = oddHit x b + count L x
    by_cases e : oddHit x b = 1
    · simp [atPoint,e] at *; omega
    have z : oddHit x b = 0 := by unfold oddHit at *; omega
    simpa [atPoint,z] using ih

theorem marked {b : Box d} : b ∈ atPoint L x ↔ b ∈ L ∧ oddHit x b = 1 := by
  simp [atPoint]

theorem two (h : count L x = 2) : ∃ b c, atPoint L x = [b,c] := by
  have e := (point_size L x).trans h
  generalize atPoint L x = T at e ⊢
  cases T with
  | nil => contradiction
  | cons b T =>
    cases T with
    | nil => simp at e
    | cons c T =>
      cases T with
      | nil => exact ⟨b,c,rfl⟩
      | cons t U => simp at e

theorem split (cov : Double L) (q : atPoint L x = [b,c]) (p : serves L i x) :
    axis b i ≠ axis c i := by
  have n : count L x = 2 := by rw [←point_size,q]; rfl
  obtain ⟨r,m,s,k,a,g,v⟩ := split_pair cov p n
  have u := marked.mpr ⟨m,a⟩
  have t := marked.mpr ⟨k,g⟩
  simp only [q,List.mem_cons] at u t
  grind

theorem side {t : Box d} (z : count L (put x i none) = 0) (m : t ∈ carriers L i x) :
    isPair (axis t i) = 1 := by
  obtain ⟨u,e⟩ := List.mem_filter.mp m
  have a := in_line e none
  rw [Corner.absent u z] at a
  cases g : axis t i with
  | one v => simp [g,edge,overlap,Side.hit] at a; grind
  | omitOne v => rfl

private theorem anchor {t : Box d} (i : Fin d) (m : t ∈ atPoint L x) :
    t ∈ carriers L i x := by
  obtain ⟨u,e⟩ := marked.mp m
  exact carried (u:=axis x i) u (by rw [put_back,e])

/-- The extra occurrence is not a member of the light pair. -/
theorem third (cov : Double L) (p : serves L i x) (n : count L x = 2) :
    ∃ t ∈ carriers L i x, oddHit x t = 0 := by
  apply Classical.byContradiction; intro no
  have e : carriers L i x = atPoint L x := by
    have same (M : List (Box d)) (sub : ∀ t ∈ M, t ∈ L) :
        carriers M i x = atPoint M x := by
      induction M with
      | nil => rfl
      | cons t M ih =>
        have m := sub t (by simp)
        have row := ih (fun v k => sub v (List.mem_cons_of_mem _ k))
        have iff : meets i x t = true ↔ oddHit x t = 1 := by
          constructor
          · intro a
            have nz : oddHit x t ≠ 0 := fun z => no ⟨t,List.mem_filter.mpr ⟨m,a⟩,z⟩
            unfold oddHit at *; omega
          intro a
          exact (List.mem_filter.mp (anchor i (marked.mpr ⟨m,a⟩))).2
        unfold carriers atPoint at *
        simp only [List.filter_cons,iff,decide_eq_true_eq,row]
    exact same L (fun _ a => a)
  have h := Corner.line_mod cov x i
  rw [p.1.1,carrier_sum,e,point_size,n] at h; contradiction

def Common (L : List (Box d)) (i : Fin d) (x : Window d)
    (b c : Box d) : Prop :=
  isPair (axis b i) = 1 ∧ isPair (axis c i) = 1 ∧
    ∃ t ∈ L, isPair (axis t i) = 1 ∧ edge (axis t i) (axis x i) = 0 ∧
      ∀ j, i ≠ j → edge (axis t j) (axis x j) = 1

theorem complete (cov : Double L) (q : atPoint L x = [b,c]) (p : serves L i x)
    (z : count L (put x i none) = 0) : Common L i x b c := by
  have n : count L x = 2 := by rw [←point_size,q]; rfl
  obtain ⟨t,m,g⟩ := third cov p n
  have a := in_line (List.mem_filter.mp m).2 (axis x i)
  rw [put_back,g] at a
  exact ⟨side z (anchor i (by simp [q])),side z (anchor i (by simp [q])),
    t,(List.mem_filter.mp m).1,side z m,a.symm,fun j ne => transverse m ne⟩

noncomputable def splitAxes (L : List (Box d)) (b c : Box d) (k j : Fin d) :=
  if axis b j ≠ axis c j then component L k j else 0

noncomputable def support (L : List (Box d)) (x : Window d) (b c : Box d) (k j : Fin d) :=
  if Common L j x b c then splitAxes L b c k j else 0

/-- A geometric catalogue test. Does not refer to crowd, productivity,
billing or island membership. -/
def Fan (L : List (Box d)) (b c : Box d) (n : Nat) :=
  ∃ x k, atPoint L x = [b,c] ∧ 4 ≤ sumI (splitAxes L b c k) ∧
    n ≤ sumI (support L x b c k)

theorem split_bound (cov : Double L) (q : atPoint L x = [b,c]) (p : serves L i x) :
    crowd L x ≤ sumI (splitAxes L b c i) ∧ stars L x ≤ sumI (support L x b c i) := by
  have e (j) (u : serves L j x) : splitAxes L b c i j = 1 := by
    simp [splitAxes,split cov q u,component,linked p u]
  constructor
  · apply sumI_mono; intro j
    by_cases v : serves L j x
    · simp [e j v,vote,v]
    simp [vote,v]
  apply sumI_mono; intro j
  by_cases v : serves L j x
  · by_cases z : count L (put x j none) = 0
    · simp [primary,z,vote,v,support,complete cov q v z,e j v]
    simp [primary,z]
  simp [primary,vote,v]

theorem fan (cov : Double L) (w : Five L) (h : load L x ≠ 0)
    (q : atPoint L x = [b,c]) : Fan L b c (stars L x) := by
  obtain ⟨_,m,_⟩ := size_spec w h
  obtain ⟨i,p⟩ : ∃ i, serves L i x := by
    apply Classical.byContradiction; intro no
    have z (j) : vote L x j = 0 := ite_eq_right fun p => no ⟨j,p⟩
    rw [crowd,funext z,sumI_zero] at m; omega
  exact ⟨x,i,q,Nat.le_trans m (split_bound cov q p).1,(split_bound cov q p).2⟩

end Ternary.Active.Refine.Foot.Offset.Carrier
