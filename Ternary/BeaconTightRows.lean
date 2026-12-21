import Ternary.BeaconTightPlane
namespace Ternary.Active.Refine.Foot.Offset.BeaconT
open Chart Lower Corner Cascade Toll Toll.Contact RG High RingTight SpanT FoldT
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k l : Fin d}
set_option maxHeartbeats 1000000


structure Core (L : List (Box d)) (K : Window d → Nat) (a : Window d) (i j : Fin d) : Prop
    extends Regular L K a i j where
  fifty : lines L K j=50

namespace Core
variable (f : Core L K a i j)
include f

theorem paired (e : dims L i j k=1) (x) (v : allAt k (holeAt L K j) x≠0) :
    allAt k (holeAt L K j) x=2 := by
  let g (x) := K x * vote L x j
  let q (x) := if axis x j=none then g x else 0
  have eq (y) : holeAt L K j y=q y := by
    by_cases n : K y=0
    · simp [holeAt,q,g,n]
    by_cases b : serves L j y
    · by_cases z : count L y=0
      · simp [holeAt,q,g,f.star n z b,emptyAt,z]
      simp [holeAt,q,f.ordinary n b z,emptyAt,z]
    simp [holeAt,q,g,vote,b]
  have test (k) (ne : k ≠ j) (ck : component L i k=1) (x) (v : allAt k q x ≠ 0) : allAt k q x = 2 := by
    obtain ⟨t,m⟩ := any_nonzero _ _ _ v
    let y := put x k t
    have n : K y ≠ 0 := by intro c; unfold y at c; simp [q,g,c] at m
    have p : axis y j = none := by
      apply Classical.byContradiction;intro c;unfold y at c;simp [q,c] at m
    have b : serves L j y := by
      apply Classical.byContradiction;intro c;unfold y at c;simp [q,g,vote,c] at m
    obtain ⟨u,z⟩ := SpanT.cross (f.there k ne ck y n b)
    have ny : K (put y j u) ≠ 0 := by rw [f.s.closed _ _ b];exact n
    have hits := f.back k ne ck _ ny z
    have part (a) : vote L (put (put y j u) k a) j = q (put y k a) := by
      have nx : K (put (put y j u) k a) ≠ 0 := by rw [f.s.closed _ _ z];exact ny
      rw [put_comm _ _ _ _ _ (Ne.symm ne)] at nx ⊢
      by_cases b' : serves L j (put y k a)
      · rw [f.s.closed _ _ b'] at nx
        simp [q,g,vote,b',keep b',axis_put_other _ _ _ _ ne,p,
          show K (put y k a)=1 by have := f.s.binary (put y k a);omega]
      have e : ¬serves L j (put (put y k a) j u) := fun t => b' (by
        simpa only [put_twice,put_back] using keep t (axis (put y k a) j))
      simp [q,g,vote,e,b']
    simp only [Contact.hits,allAt,sum4,sum3,part] at hits
    simp only [y,put_twice] at hits
    exact hits

  rw [funext eq] at v ⊢
  have ne : k≠j := by intro a;subst k;simp [dims] at e
  exact test k ne (by simpa [dims,ne] using e) x v

theorem fullPlane (ek : dims L i j k=1) (el : dims L i j l=1) (dkl : k≠l)
    (p : SpanT.area (dims L i j) (fix a j) x) :
    ∃ u v, holeAt L K j (put (put x l u) k v) ≠ 0 := by
  let H := holeAt L K j
  let G := grid (dims L i j) (fix a j)
  let D y := 2*allAt k G y - 3*allAt k H y
  have b (y) : D y + 3*allAt k H y = 2*allAt k G y := by
    apply Nat.sub_add_cancel
    by_cases v : allAt k H y=0
    · omega
    have t : allAt k H y=2 := f.paired ek _ v
    obtain ⟨u,m⟩ := any_nonzero _ _ _ v
    have : 3≤allAt k G y := room ek (f.chart m)
    omega
  have t := congrArg (census 1 1) (funext b)
  rw [census_add,census_mul,census_mul,average,average] at t
  have : census 1 1 H=50 := f.fifty
  have : census 1 1 G=81 := f.space
  apply Classical.byContradiction;intro no
  have big (u : Fin 3) : 6 ≤ D (put x l (some u)) := by
    have n (v) : H (put (put x l (some u)) k v)=0 :=
      Classical.byContradiction (fun t => no ⟨_,_,t⟩)
    have z : allAt k H (put x l (some u))=0 := by simp [allAt,sum4,sum3,n]
    have c : SpanT.area (dims L i j) (fix a j) (put x l (some u)) := by
      intro m
      by_cases e : l=m
      · subst m;simp [axis_put_self,el]
      rw [axis_put_other _ _ _ _ e];exact p m
    have r := room ek (x:=put x l (some u)) (u:=axis (put x l (some u)) k) (by rwa [put_back])
    unfold D G;omega
  let F y := if axis y k=none then allAt k D y else 0
  have q (u) : F (put (put x k none) l u) = 4*D (put x l u) := by
    simp only [F,axis_put_self,ite_true,
      put_comm _ _ _ _ _ dkl,allAt,sum4,sum3,D,put_twice];omega
  have z := point_lower (fun y => if axis y l=none then allAt l F y else 0)
    (put (put x k none) l none)
  rw [pin,axis_put_self,ite_eq_left rfl] at z
  have cp : census 1 1 F = census 1 1 D := pin D k
  rw [cp] at z
  simp only [allAt,sum4,sum3,put_twice,q] at z
  have := big 0;have := big 1;have := big 2
  omega
end Core

end Ternary.Active.Refine.Foot.Offset.BeaconT
