import Ternary.PrismTightStars
namespace Ternary.Active.Refine.Foot.Offset.PrismT
open Chart Lower Corner Cascade Toll Toll.Contact RG High RingTight SpanT FoldT
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k : Fin d}

namespace Tight
variable (f : Tight L K a i)
include f

theorem allOrd (r : Regular L K a i j) (n : K x ≠ 0) (z : count L x≠0)
    (l) (cl : component L i l=1) : axis x l ≠ none := by
  obtain ⟨k,g⟩ : ∃ k, serves L k x := by
    cases f.s.connected x n with
    | here => exact ⟨i,f.s.direction⟩
    | step _ t v => exact ⟨_,keep t v⟩
  by_cases e : k=l
  · subst l;exact r.ordinary n g z
  obtain ⟨v,q⟩ := g.2
  have t := f.hit (r.closed n g v) q (keep g v) l
  have eq := (fixed_outside f.s.direction (f.s.connected _ n)).2 k g
  have c : component L k l=1 := ite_eq_left (same_component (eq.trans (rank_eq (by omega : component L i l ≠ 0))))
  rw [c,show vote L (put x k v) l=0 from ite_eq_right
    (fun h => e (High.only f.s r.m (r.closed n g v) q (keep g v) h))] at t
  obtain ⟨u,h⟩ := SpanT.cross (show Contact.hits L k l (put x k v)=2 by omega)
  rw [put_twice] at h
  have t := r.ordinary (r.closed n g u) h (fun p => e (High.only f.s r.m (r.closed n g u) p (keep g u) h))
  rwa [axis_put_other _ _ _ _ e] at t

private theorem inactive (r : Regular L K a i j) (x : Window d) (bad : ¬serves L j x) :
    allAt j (occ L K) x ≤ 2 := by
  let A l y := K y * vote L y l
  have cap (l) : allAt j (A l) x + 2*(if l=j then 1 else 0) ≤ 2*component L i l := by
    by_cases ne : l=j
    · subst l
      have off (u) : ¬serves L j (put x j u) := fun h => bad (by simpa only [put_twice,put_back] using keep h (axis x j))
      simp [A,allAt,sum4,sum3,vote,off,r.cj]
    rw [ite_eq_right ne]
    by_cases b : allAt j (A l) x = 0
    · omega
    obtain ⟨u,v⟩ := any_nonzero _ _ _ b
    have n : K (put x j u) ≠ 0 := fun e => v (by simp [A,e])
    have g : serves L l (put x j u) := Classical.byContradiction fun e => v (by simp [A,vote,e])
    have cl : component L i l=1 := ite_eq_left (same_component
      ((fixed_outside f.s.direction (f.s.connected _ n)).2 l g).symm)
    obtain ⟨t,y⟩ := SpanT.cross (r.back l ne cl _ n g)
    have s := r.there l ne cl _ (r.closed n g t) y
    rw [put_comm _ _ _ _ _ (Ne.symm ne)] at s
    simp only [Contact.hits,allAt,put_twice] at s
    have m (b) : A l (put x j b) ≤ vote L (put (put x l t) j b) l := by
      rw [put_comm _ _ _ _ _ ne]
      by_cases p : serves L l (put x j b)
      · simp [A,vote,p,keep p,f.s.binary]
      simp [A,vote,p]
    have := Nat.add_le_add (m none) (Nat.add_le_add (Nat.add_le_add (m (some 0)) (m (some 1))) (m (some 2)))
    simp only [allAt,sum4,sum3] at s ⊢;omega
  have hi := sumI_mono cap
  rw [sumI_add,sumI_mul,sumI_delta,sumI_mul,r.five] at hi
  have b (y) : 3*occ L K y ≤ sumI (fun l => A l y) := by
    simp only [A,sumI_mul]
    change 3*occ L K y ≤ K y * crowd L y
    by_cases n : K y=0
    · simp [occ,n]
    by_cases z : count L y=0
    · simp [occ,occupied,z]
    have := (f.exact y n).1 z
    simp [occ,occupied,z,show K y=1 by have := f.s.binary y;omega,this]
  have q := b (put x j none)
  have u := b (put x j (some 0));have v := b (put x j (some 1));have t := b (put x j (some 2))
  simp only [allAt,sum4,sum3,sumI_add] at hi ⊢
  omega

theorem short (m : subtotal K (multiple L)=0) (e : subtotal K (spare L) ≤ 29) :
    subtotal K (emptyAt L) ≤ 255 := by
  have eq := f.eq
  by_cases b : subtotal K (emptyAt L)<3
  · omega
  obtain ⟨j,t,c⟩ := saturate f.h f.w f.s m (by omega) (by omega)
  have r : Regular L K a i j := ⟨t,fun n z g => f.early m e n z g⟩
  have row (x) : (if axis x j=none then allAt j (occ L K) x else 0) ≤
      2*grid (dims L i j) (fix a j) x + holeAt L K j x := by
    by_cases u : axis x j=none
    · rw [ite_eq_left u]
      by_cases v : allAt j (occ L K) x=0
      · omega
      obtain ⟨b,p⟩ := any_nonzero _ _ _ v
      have n : K (put x j b) ≠ 0 := fun e => p (by simp [occ,e])
      have z : count L (put x j b) ≠ 0 := fun e => p (by simp [occ,occupied,e])
      have a0 : SpanT.area (dims L i j) (fix a j) x := by
        intro k
        by_cases ne : k=j
        · subst k;simp [dims,fix,u]
        have p := axis_put_other x j k b (Ne.symm ne)
        by_cases ck : component L i k=0
        · have y := f.s.fixed _ n k ck
          rw [p] at y
          simp [dims,fix,ne,ck,y]
        have bit : component L i k=1 := by unfold component at ck ⊢;split <;> grind
        have y := f.allOrd r n z k bit
        rw [p] at y
        simp [dims,ne,bit,y]
      rw [show grid (dims L i j) (fix a j) x=1 from ite_eq_left a0]
      by_cases g : serves L j x
      · rw [f.s.closed _ _ g] at n
        have zero : count L x=0 := Classical.byContradiction fun y => r.ordinary n g y u
        have o : holeAt L K j x=1 := by simp [holeAt,vote,g,emptyAt,zero,show K x=1 by have := f.s.binary x;omega]
        have h (b) : occ L K (put x j (some b)) ≤ 1 := by
          have := f.s.binary (put x j (some b)); unfold occ occupied; split <;> omega
        have := h 0;have := h 1;have := h 2
        rw [allAt,sum4,sum3,←u,put_back,show occ L K x=0 by simp [occ,occupied,zero]]
        omega
      have := f.inactive r x g;omega
    rw [ite_eq_right u];omega
  have y := census_mono 1 1 row
  rw [pin,census_add,census_mul,r.space] at y
  change subtotal K (occupied L) ≤ 2*81 + lines L K j at y
  omega

end Tight
end Ternary.Active.Refine.Foot.Offset.PrismT
