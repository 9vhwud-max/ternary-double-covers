import Ternary.FootProject

/-! A bounded search in five dimensions. A trial is not asserted
to extend to an exact double cover in any ambient dimension. -/
namespace Ternary.Active.Refine.Foot
open Lower Chart SupportCode
variable {d s : Nat} {L : List (Box d)} {K : Window d → Nat}
  {M : Fin d → Window d → Nat} {a : Window d} {i : Fin d}

def Triangle (B : List (Box s)) (J : Window s → Nat) (x : Window s) (j : Fin s) :=
  (∀ u, J (put x j u) = 1) ∧ allAt j (count B) x = 6

structure Trial (B : List (Box 5)) (J : Window 5 → Nat) : Prop where
  binary : ∀ x, J x ≤ 1
  unit : census 1 1 J = subtotal J (count B) + 1
  mass : ∀ x, J x = 1 → count B x = 0 ∨ count B x = 2
  triangles : ∀ x, J x = 1 → ∃ j, Triangle B J x j
  total : B.length ≤ 135
  footprints : ∀ b ∈ B, 6 ≤ area J b ∧ area J b ≤ 32
  dense : ∃ b ∈ B, 11 ≤ area J b
  price : 256*B.length + 78 ≤ 34*subtotal J (count B)

theorem all_triangles (h : Double L) (r : Runs L K M) (loss : Deficient L K)
    (mini : Irreducible L K) (six : ∀ x, degree M x ≤ 6)
    (x : Window d) (k : K x = 1) :
    ∃ j, serves L j x ∧ Triangle L K x j := by
  have p : degree M x ≠ 0 := by
    by_cases z : count L x = 0
    · rw [r.hole h x z,k]; omega
    have := (core_law h r loss mini).2 x k
    omega
  obtain ⟨j,u⟩ : ∃ j, allAt j (M j) x ≠ 0 := by
    apply Classical.byContradiction; intro no
    have z (j) : allAt j (M j) x = 0 := Classical.byContradiction fun e => no ⟨j,e⟩
    simp only [degree,z,sumI_zero] at p; contradiction
  have e := (r.line j x u).1
  have along (t) : K (put x j t) = 1 := by
    apply (r.line j _ _).2
    simpa only [allAt,sum4,sum3,put_twice] using u
  have eq (t) : count L (put x j t) + 2*emptyAt L (put x j t) = 2 := by
    rcases tight h r loss mini six _ (along t) with z|z <;> simp [emptyAt,z]
  refine ⟨j,e,along,?_⟩
  have b := odd_unique h j x e.1.1
  obtain ⟨v,z⟩ := e.2
  obtain ⟨t,w,y,_,_,ord⟩ := arrange (fun _ => 0) v
  unfold allAt at b ⊢
  rw [←ord] at b ⊢
  rw [show emptyAt L (put x j v) = 1 by simp [emptyAt,z]] at b
  have := eq t; have := eq w; have := eq y
  omega

theorem core_area (S : Island L K a i) (cap5 : sumI (component L i) = 5)
    {U : Window d → Nat} (sub : ∀ c, U c ≤ K c) (b : Box d) : area U b ≤ 32 := by
  have t := fibre b (hits U b) (fun v => Nat.le_trans (Nat.mul_le_mul_right _
      (Nat.le_trans (sub v) (S.binary v))) (Nat.le_of_eq (Nat.one_mul _)))
    (component L i) a (fun v n => S.fixed v (fun z => by
      have : U v = 0 := Nat.eq_zero_of_le_zero (by have := sub v; omega)
      simp [hits,this] at n))
  rw [cap5] at t
  exact t

set_option maxHeartbeats 750000 in
theorem reduce (h : Double L) (w : Five L) (S : Island L K a i)
    (cap5 : sumI (component L i) = 5)
    {U : Window d → Nat} (sub : ∀ c, U c ≤ K c) (r : Runs L U M)
    (loss : Deficient L U) (mini : Irreducible L U) :
    ∃ B J, Trial B J ∧ census 1 1 J = census 1 1 U ∧ B.length = total L (used U) := by
  have bf (j) : component L i j ≤ 1 := by unfold component; split <;> omega
  have sect := compress (component L i) a bf
  rw [cap5] at sect
  obtain ⟨q⟩ := sect
  let B := q.project U L
  let J := fun x => U (q.lift x)
  have below (x) (e : U x ≠ 0) : K x ≠ 0 := by have := sub x; omega
  have fixed : Fixed (component L i) a U := fun x e => S.fixed x (below x e)
  have len : B.length = total L (used U) := q.length U L
  have vol : census 1 1 J = census 1 1 U := q.integral U fixed
  have m (x) (u : J x = 1) : count B x = count L (q.lift x) := q.mass fixed L x u
  have mass : subtotal J (count B) = subtotal U (count L) := by
    have k (x) : J x * count B x = U (q.lift x) * count L (q.lift x) := by
      have := r.binary (q.lift x)
      by_cases e : J x = 1
      · rw [m x e]
      unfold J at *; rw [show U (q.lift x) = 0 by omega]; simp
    unfold subtotal; rw [funext k]
    exact q.integral (fun y => U y * count L y) (fun x n => fixed x (fun z => by simp [z] at n))
  have six (x) : degree M x ≤ 6 := Nat.le_trans (degree_bound h r w x) (by decide)
  have area32 := core_area S cap5 sub
  have pk := packing h r loss mini area32
  have occ := (local_mass h U).2
  have price : 256*B.length + 78 ≤ 34*subtotal J (count B) := by
    rw [mass,len]; omega
  have unit := (core_law h r loss mini).1
  refine ⟨B,J,⟨fun x => r.binary (q.lift x),by rw [vol,mass,unit],?_,?_,?_,?_,?_,price⟩,vol,len⟩
  · intro x hx
    rw [m x hx]; exact tight h r loss mini six _ hx
  · intro x hx
    obtain ⟨j,e,p,t⟩ := all_triangles h r loss mini six (q.lift x) hx
    have b := below (q.lift x) (by change J x ≠ 0; omega)
    have eq := (fixed_outside S.direction (S.connected _ b)).2 j e
    have one : component L i j = 1 := ite_eq_left (same_component eq.symm)
    obtain ⟨k,mv⟩ := q.move j (by omega)
    have inside (u) : J (put x k u) = 1 := by unfold J; rw [mv,p]
    have line (u) : count B (put x k u) = count L (put (q.lift x) j u) := by
      rw [m _ (inside u),mv]
    exact ⟨k,inside,by simp only [allAt,sum4,sum3,line]; exact t⟩
  · have t : census 1 1 U ≤ 4^5 :=
      Nat.le_trans (census_mono 1 1 sub) (by simpa only [cap5] using S.size)
    omega
  · intro b e
    obtain ⟨v,k,rfl⟩ := List.mem_map.mp e
    obtain ⟨a',y⟩ := List.mem_filter.mp k
    have n : area U v ≠ 0 := of_decide_eq_true y
    unfold J; rw [(q.restrict_hits fixed v n).2]
    exact ⟨(six_area h r loss mini v a').resolve_left n,area32 v⟩
  · obtain ⟨v,e,a',_⟩ := dense h r loss mini
    have n : area U v ≠ 0 := by omega
    refine ⟨q.side v,List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨e,decide_eq_true n⟩,rfl⟩,?_⟩
    unfold J; rw [(q.restrict_hits fixed v n).2]
    exact a'

end Ternary.Active.Refine.Foot
