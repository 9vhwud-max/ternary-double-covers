import Ternary.SpanTightContact
import Ternary.SpanTightGrid
namespace Ternary.Active.Refine.Foot.Offset.SpanT
open Chart Lower Corner Cascade Toll Toll.Contact RG High RingTight
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k : Fin d}

noncomputable def occ (L : List (Box d)) (K : Window d → Nat) (x : Window d) :=
  K x * occupied L x

theorem cross {u v : Fin d} (t : Contact.hits L u v x = 2) :
    ∃ l, serves L v (put x u l) := by
  obtain ⟨l,h⟩ := any_nonzero (fun y => vote L y v) u x (show Contact.hits L u v x ≠ 0 by omega)
  exact ⟨l,Classical.byContradiction (fun p => by simp [vote,p] at h)⟩

namespace Profile
variable (f : Profile L K a i j)
include f

theorem closed (n : K x ≠ 0) (g : serves L k x) (u) : K (put x k u) ≠ 0 := by
  rw [f.s.closed _ _ g];exact n

theorem positive (n : K x ≠ 0) (g : serves L k x) (p : axis x k ≠ none) : occ L K x = 1 := by
  have z : count L x ≠ 0 := fun t => p (High.star f.h f.s f.m f.b n t g)
  simp [occ,occupied,z,show K x=1 by have := f.s.binary x;omega]

theorem ordinary (n : K x ≠ 0) (g : serves L k x) (z : count L x ≠ 0) : axis x k ≠ none := by
  obtain ⟨u,t⟩ := g.2
  have a := High.star f.h f.s f.m f.b (f.closed n g u) t (keep g u)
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
  obtain ⟨v,h⟩ := cross (f.back k ne ck _ n g)
  have t := f.across ne ck (f.closed n g v) h (axis y k) (f.ordinary n g z)
  rw [put_twice,put_back] at t
  simp only [y,allAt,put_twice] at t
  exact t

theorem horizontal (ne : k ≠ j) (ck : component L i k=1)
    (n : K x ≠ 0) (g : serves L j x) : axis x k ≠ none := by
  obtain ⟨u,h⟩ := cross (f.there k ne ck _ n g)
  have v := f.closed n g u
  have z : count L (put x j u) ≠ 0 := fun p => ne (High.only f.s f.m v p h (keep g u))
  have a := f.ordinary v h z
  rw [axis_put_other _ _ _ _ (Ne.symm ne)] at a
  exact a

theorem bound (ne : k ≠ j) (ck : component L i k=1)
    (n : K x ≠ 0) (g : serves L j x) :
    allAt k (holeAt L K j) x ≤ 2 := by
  obtain ⟨u,h⟩ := cross (f.there k ne ck _ n g)
  have q := f.back k ne ck _ (f.closed n g u) h
  have one (v) : holeAt L K j (put x k v) ≤ vote L (put (put x j u) k v) j := by
    rw [put_comm _ _ _ _ _ (Ne.symm ne)]
    have := f.s.binary (put x k v)
    by_cases r : serves L j (put x k v)
    · simp [holeAt,vote,r,keep r,emptyAt]; split <;> simp <;> omega
    simp [holeAt,vote,r]
  rw [←q]
  exact Nat.add_le_add (one none) (Nat.add_le_add (Nat.add_le_add (one (some 0)) (one (some 1))) (one (some 2)))

end Profile
end Ternary.Active.Refine.Foot.Offset.SpanT
