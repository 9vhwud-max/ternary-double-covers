import Ternary.SpanTightCross
namespace Ternary.Active.Refine.Foot.Offset.SpanT
open Chart Lower Corner Cascade Toll Toll.Contact RG High RingTight
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k : Fin d}


noncomputable def dims (L : List (Box d)) (i j k : Fin d) := if k=j then 0 else component L i k
def fix (a : Window d) (j k : Fin d) := if k=j then none else axis a k

noncomputable def vac (L : List (Box d)) (K : Window d → Nat) (a : Window d) (i j : Fin d)
    (x : Window d) :=
  if allAt j (occ L K) x = 0 then grid (dims L i j) (fix a j) x else 0

theorem in_hole (v : holeAt L K j x ≠ 0) :
    K x ≠ 0 ∧ count L x = 0 ∧ serves L j x := by
  unfold holeAt emptyAt vote at v
  by_cases g : serves L j x <;> by_cases z : count L x=0 <;> simp_all

theorem dim_bit (L : List (Box d)) (i j k) : dims L i j k ≤ 1 := by
  unfold dims component; (repeat' split) <;> decide

theorem room {u : Cut} (e : dims L i j k=1) (p : area (dims L i j) (fix a j) (put x k u)) :
    3 ≤ allAt k (grid (dims L i j) (fix a j)) x := by
  have t (v : Fin 3) : grid (dims L i j) (fix a j) (put x k (some v))=1 := by
    apply ite_eq_left
    intro l
    by_cases b : k=l
    · subst l; simp [e,axis_put_self]
    rw [axis_put_other _ _ _ _ b,←axis_put_other x k l u b]
    exact p l
  simp [allAt,sum4,sum3,t]

namespace Profile
variable (f : Profile L K a i j)
include f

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
    area (dims L i j) (fix a j) x := by
  obtain ⟨n,z,g⟩ := in_hole v
  intro k
  by_cases e : k=j
  · subst k;simp [dims,fix,High.star f.h f.s f.m f.b n z g]
  by_cases ck : component L i k=0
  · simp [dims,fix,e,ck,f.s.fixed x n k ck]
  have bit : component L i k=1 := by unfold component at ck ⊢;split <;> grind
  simp [dims,e,bit,f.horizontal e bit n g]

theorem many : 8 ≤ census 1 1 (vac L K a i j) := by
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
    rw [ite_eq_left (High.star f.h f.s f.m f.b n z g)]
    have h : holeAt L K j x=1 := by simp [holeAt,vote,g,emptyAt,z,show K x=1 by have := f.s.binary x;omega]
    unfold grid;split <;> omega
  have t := census_mono 1 1 v
  have c : census 1 1 (holeAt L K j) = 46 := f.cnt
  have p : census 1 1 (occ L K) = 192 := f.P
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
      have p : area (dims L i j) (fix a j) (put x k u) := by
        unfold vac grid at v
        by_cases a0 : area (dims L i j) (fix a j) (put x k u)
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
      have out : ¬area (dims L i j) (fix a j) (put x k none) := by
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
    census 1 1 (pr (vac L K a i j) k) ≤ 16 ∧
    4*census 1 1 (vac L K a i j) ≤ 3*census 1 1 (pr (vac L K a i j) k) := by
  have y := census_mono 1 1 (f.plane e)
  have c : census 1 1 (holeAt L K j) = 46 := f.cnt
  rw [census_add,census_mul,census_mul,average,c,census_mul,average,f.space] at y
  have b (x) : allAt k (vac L K a i j) x ≤ 3*pr (vac L K a i j) k x := by
    unfold pr
    split
    · omega
    have off : vac L K a i j (put x k none)=0 := by
      have out : ¬area (dims L i j) (fix a j) (put x k none) := by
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

theorem absurd : False := by
  have t := shadow_limit _ f.dim_sum (dim_bit _ _ _) (vac L K a i j) (by
    intro x;unfold vac grid;(repeat' split) <;> decide) f.small
  exact Nat.not_lt_of_ge f.many t

end Profile

theorem exclude (h : Double L) (w : Five L) (s : Island L K a i)
    (m : subtotal K (multiple L)=0) (b : subtotal K (lateHole L)=0)
    (z : subtotal K (emptyAt L)=230) (p : subtotal K (occupied L)=192) : False := by
  obtain ⟨j,f⟩ := profile h w s m b z p
  exact f.absurd

end Ternary.Active.Refine.Foot.Offset.SpanT
