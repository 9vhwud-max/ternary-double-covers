import Ternary.FoldTightEven
import Ternary.FoldTightShadow
/-! Two-sided contacts and empty-row projections for any ordinary saturated direction. -/
namespace Ternary.Active.Refine.Foot.Offset.FoldT
open Chart Lower Corner Cascade Toll Toll.Contact RG High RingTight SpanT
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k : Fin d}

structure Regular (L : List (Box d)) (K : Window d → Nat)
    (a : Window d) (i j : Fin d) : Prop extends Saturated L K a i j where
  star : ∀ {x : Window d} {k : Fin d}, K x ≠ 0 → count L x=0 → serves L k x → axis x k = none

namespace Regular
variable (f : Regular L K a i j)
include f

theorem closed (n : K x ≠ 0) (g : serves L k x) (u) : K (put x k u) ≠ 0 := by
  rw [f.s.closed _ _ g];exact n

theorem positive (n : K x ≠ 0) (g : serves L k x) (p : axis x k ≠ none) : occ L K x = 1 := by
  have z : count L x ≠ 0 := fun t => p (f.star n t g)
  simp [occ,occupied,z,show K x=1 by have := f.s.binary x;omega]

theorem ordinary (n : K x ≠ 0) (g : serves L k x) (z : count L x ≠ 0) : axis x k ≠ none := by
  obtain ⟨u,t⟩ := g.2
  have a := f.star (f.closed n g u) t (keep g u)
  rw [axis_put_self] at a
  intro p
  rw [a,←p,put_back] at t
  contradiction

theorem full (n : K x ≠ 0) (g : serves L j x) :
    3 ≤ allAt j (occ L K) x := by
  have y (v : Fin 3) : occ L K (put x j (some v))=1 :=
    f.positive (f.closed n g _) (keep g _) (by rw [axis_put_self];simp)
  simp [allAt,sum4,sum3,y]

theorem across (ne : k ≠ j) (ck : component L i k=1)
    (n : K x ≠ 0) (g : serves L j x) (v : Cut) (ord : v ≠ none) :
    2 ≤ allAt j (occ L K) (put x k v) := by
  have p (l) : vote L (put x j l) k ≤ occ L K (put (put x k v) j l) := by
    rw [put_comm _ _ _ _ _ ne]
    by_cases r : serves L k (put x j l)
    · rw [f.positive (f.closed (f.closed n g l) r v) (keep r v) (by rw [axis_put_self];exact ord)]
      simp [vote,r]
    simp [vote,r]
  have q := f.there _ ne ck _ n g
  rw [←q]
  exact Nat.add_le_add (p none) (Nat.add_le_add (Nat.add_le_add (p (some 0)) (p (some 1))) (p (some 2)))

theorem two (p : allAt j (occ L K) x ≠ 0) : 2 ≤ allAt j (occ L K) x := by
  obtain ⟨u,b⟩ := any_nonzero _ _ _ p
  let y := put x j u
  have n : K y ≠ 0 := fun e => b (by change occ L K y=0;simp [occ,e])
  have z : count L y ≠ 0 := fun e => b (by change occ L K y=0;simp [occ,occupied,e])
  have live (t) (nt : K t ≠ 0) : ∃ k, serves L k t := by
    cases f.s.connected t nt with
    | here => exact ⟨i,f.s.direction⟩
    | step _ t v => exact ⟨_,keep t v⟩
  obtain ⟨k,g⟩ := live y n
  by_cases ne : k=j
  · subst k
    have t := f.full n g
    simp only [y,allAt,put_twice] at t ⊢
    omega
  have r := (fixed_outside f.s.direction (f.s.connected y n)).2 k g
  have ck : component L i k=1 := ite_eq_left (same_component r.symm)
  obtain ⟨v,h⟩ := SpanT.cross (f.back k ne ck _ n g)
  have t := f.across ne ck (f.closed n g v) h (axis y k) (f.ordinary n g z)
  rw [put_twice,put_back] at t
  simp only [y,allAt,put_twice] at t
  exact t

theorem horizontal (ne : k ≠ j) (ck : component L i k=1)
    (n : K x ≠ 0) (g : serves L j x) : axis x k ≠ none := by
  obtain ⟨u,h⟩ := SpanT.cross (f.there k ne ck _ n g)
  have v := f.closed n g u
  have z : count L (put x j u) ≠ 0 := fun p => ne (High.only f.s f.m v p h (keep g u))
  have a := f.ordinary v h z
  rw [axis_put_other _ _ _ _ (Ne.symm ne)] at a
  exact a

theorem bound (ne : k ≠ j) (ck : component L i k=1)
    (n : K x ≠ 0) (g : serves L j x) :
    allAt k (holeAt L K j) x ≤ 2 := by
  obtain ⟨u,h⟩ := SpanT.cross (f.there k ne ck _ n g)
  have q := f.back k ne ck _ (f.closed n g u) h
  have one (v) : holeAt L K j (put x k v) ≤ vote L (put (put x j u) k v) j := by
    rw [put_comm _ _ _ _ _ (Ne.symm ne)]
    have := f.s.binary (put x k v)
    by_cases r : serves L j (put x k v)
    · simp [holeAt,vote,r,keep r,emptyAt]; split <;> simp <;> omega
    simp [holeAt,vote,r]
  rw [←q]
  exact Nat.add_le_add (one none) (Nat.add_le_add (Nat.add_le_add (one (some 0)) (one (some 1))) (one (some 2)))



theorem dim_sum : sumI (dims L i j) = 4 := by
  have u (k) : dims L i j k + (if k=j then 1 else 0) = component L i k := by
    by_cases e : k=j
    · subst k;simp [dims,f.cj]
    simp [dims,e]
  have t := congrArg sumI (funext u)
  rw [sumI_add,sumI_delta,f.five] at t
  omega

theorem space : census 1 1 (grid (dims L i j) (fix a j)) = 81 := by
  rw [volume _ _ (dim_bit _ _ _),f.dim_sum]

theorem chart (v : holeAt L K j x ≠ 0) :
    SpanT.area (dims L i j) (fix a j) x := by
  obtain ⟨n,z,g⟩ := in_hole v
  intro k
  by_cases e : k=j
  · subst k;simp [dims,fix,f.star n z g]
  by_cases ck : component L i k=0
  · simp [dims,fix,e,ck,f.s.fixed x n k ck]
  have bit : component L i k=1 := by unfold component at ck ⊢;split <;> grind
  simp [dims,e,bit,f.horizontal e bit n g]

theorem many : 162 + lines L K j ≤ 2*census 1 1 (vac L K a i j) + subtotal K (occupied L) := by
  have v (x) :
      2*grid (dims L i j) (fix a j) x + holeAt L K j x ≤
      2*vac L K a i j x + (if axis x j = none then allAt j (occ L K) x else 0) := by
    by_cases b : holeAt L K j x=0
    · rw [b,Nat.add_zero]
      unfold vac
      by_cases z : allAt j (occ L K) x=0
      · rw [ite_eq_left z];omega
      rw [ite_eq_right z]
      unfold grid
      split
      · next a0 =>
        have q := a0 j
        simp [dims,fix] at q
        rw [ite_eq_left q]
        have := f.two z;omega
      omega
    obtain ⟨n,z,g⟩ := in_hole b
    have := f.full n g
    rw [ite_eq_left (f.star n z g)]
    have h : holeAt L K j x=1 := by simp [holeAt,vote,g,emptyAt,z,show K x=1 by have := f.s.binary x;omega]
    unfold grid;split <;> omega
  have t := census_mono 1 1 v
  have c : census 1 1 (holeAt L K j) = lines L K j := rfl
  have p : census 1 1 (occ L K) = subtotal K (occupied L) := rfl
  rw [census_add,census_mul,census_add,census_mul,pin,p,f.space,c] at t
  omega

private theorem plane (e : dims L i j k=1) (x : Window d) :
    6*pr (vac L K a i j) k x + 3*allAt k (holeAt L K j) x ≤
      2*allAt k (grid (dims L i j) (fix a j)) x := by
  have ne : k ≠ j := by intro v;subst k;simp [dims] at e
  have ck : component L i k=1 := by simpa [dims,ne] using e
  by_cases b : allAt k (holeAt L K j) x=0
  · rw [b]
    unfold pr
    split
    · omega
    next nz =>
      obtain ⟨u,v⟩ := any_nonzero _ _ _ nz
      have p : SpanT.area (dims L i j) (fix a j) (put x k u) := by
        unfold vac grid at v
        by_cases a0 : SpanT.area (dims L i j) (fix a j) (put x k u)
        · exact a0
        simp [a0] at v
      have := room e p;omega
  obtain ⟨u,v⟩ := any_nonzero _ _ _ b
  have p := room e (f.chart v)
  obtain ⟨n,z,g⟩ := in_hole v
  have q := f.bound ne ck n g
  simp only [allAt,put_twice] at q
  have off (w : Cut) : vac L K a i j (put x k w)=0 := by
    by_cases ord : w=none
    · subst w
      have out : ¬SpanT.area (dims L i j) (fix a j) (put x k none) := by
        intro m
        have t := m k
        simp [e,axis_put_self] at t
      simp [vac,grid,out]
    have t := f.across ne ck n g w ord
    rw [put_twice] at t
    exact ite_eq_right (by omega)
  have zero : pr (vac L K a i j) k x = 0 := by simp [pr,allAt,sum4,sum3,off]
  rw [zero]
  change allAt k (holeAt L K j) x ≤ 2 at q
  omega

theorem small (k) (e : dims L i j k=1) :
    census 1 1 (pr (vac L K a i j) k) + 2*lines L K j ≤ 108 ∧
    4*census 1 1 (vac L K a i j) ≤ 3*census 1 1 (pr (vac L K a i j) k) := by
  have y := census_mono 1 1 (f.plane e)
  have c : census 1 1 (holeAt L K j) = lines L K j := rfl
  rw [census_add,census_mul,census_mul,average,c,census_mul,average,f.space] at y
  have b (x) : allAt k (vac L K a i j) x ≤ 3*pr (vac L K a i j) k x := by
    unfold pr
    split
    · omega
    have off : vac L K a i j (put x k none)=0 := by
      have out : ¬SpanT.area (dims L i j) (fix a j) (put x k none) := by
        intro m
        have t := m k
        simp [e,axis_put_self] at t
      simp [vac,grid,out]
    have bin (v : Fin 3) : vac L K a i j (put x k (some v)) ≤ 1 := by
      unfold vac grid;(repeat' split) <;> decide
    rw [allAt,sum4,sum3,off]
    have := bin 0;have := bin 1;have := bin 2;omega
  have t := census_mono 1 1 b
  rw [average,census_mul] at t;omega

theorem limit (l : 40 ≤ lines L K j) (u : lines L K j ≤ 48)
    (low : 6*subtotal K (occupied L) ≤ 25*lines L K j+2) : False := by
  have t := capacity _ f.dim_sum (dim_bit _ _ _) _ l (vac L K a i j) (by
    intro x;unfold vac grid;(repeat' split) <;> decide) f.small
  have b := f.many
  unfold C at t
  omega

end Regular

end Ternary.Active.Refine.Foot.Offset.FoldT
