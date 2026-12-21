import Ternary.SurgeTightData
namespace Ternary.Active.Refine.Foot.Offset.SurgeT.Pair
open Chart Lower Corner Cascade Toll Toll.Contact RG High RingTight SpanT FoldT
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {x₀ y₀ : Window d} {i j k : Fin d}


theorem ext_row (x y : Window d) (h : ∀ i, axis x i = axis y i) : x = y := by
  induction d with
  | zero => rfl
  | succ n ih => exact Prod.ext (h 0) (ih x.2 y.2 (fun j => h j.succ))

theorem chart_point (x : Window d) :
    census 1 1 (fun y => if y=x then 1 else 0) = 1 := by
  have h (y) : SpanT.area (fun _ => 0) (axis x) y ↔ y=x := by
    constructor
    · intro u;exact ext_row _ _ (fun i => u i)
    rintro rfl i;rfl
  have t := volume (fun _ => 0) (axis x) (fun _ => by decide)
  unfold grid at t
  simp only [h,sumI_zero,Nat.pow_zero] at t;exact t

private theorem shift (x : Window d) (ne : k≠j) (u v) :
    Contact.hits L j k (put (put x k u) j v) = Contact.hits L j k x := by
  have eq (t) : vote L (put (put x k u) j t) k = vote L (put x j t) k := by
    rw [put_comm _ _ _ _ _ ne]
    by_cases e : serves L k (put x j t)
    · simp [vote,keep e,e]
    have off : ¬serves L k (put (put x j t) k u) := fun p => e (by
      simpa only [put_twice,put_back] using keep p (axis (put x j t) k))
    simp [vote,off,e]
  simp [Contact.hits,allAt,sum4,sum3,put_twice,eq]

theorem paired (f : Hard L K a i) (X : One L K x₀ j) (Y : One L K y₀ k)
    (ne : k≠j) : meet L K j k = 2*lines L K j := by
  have ck : component L i k=1 := ite_eq_left (same_component
    ((fixed_outside f.s.direction (f.s.connected _ Y.n)).2 k Y.g).symm)
  have cj : component L i j=1 := ite_eq_left (same_component
    ((fixed_outside f.s.direction (f.s.connected _ X.n)).2 j X.g).symm)
  suffices eq : Contact.hits L j k x₀=2 by
    have b (x) : holeAt L K j x * Contact.hits L j k x = 2 * holeAt L K j x := by
      by_cases v : holeAt L K j x=0
      · simp [v]
      obtain ⟨n,z,g⟩ := in_hole v
      by_cases e : put x j none = put x₀ j none
      · have p : Contact.hits L j k x=2 := by
          have t := congrArg (Contact.hits L j k) e
          simp only [Contact.hits,allAt,put_twice] at t eq ⊢
          omega
        rw [p,Nat.mul_comm]
      rw [plain f X ne ck n e g,Nat.mul_comm]
    rw [meet,subtotal,funext b,census_mul];rfl
  apply Classical.byContradiction; intro no
  let g (x) := K x * vote L x j
  let q (x) := if axis x j=none then g x else 0
  have row : census 1 1 q = lines L K j := by
    have r := returns f.h f.s j j
    have diag (x) : holeAt L K j x * Contact.hits L j j x = 4 * holeAt L K j x := by
      by_cases t : serves L j x
      · rw [show Contact.hits L j j x=4 by simp [Contact.hits,allAt,sum4,sum3,vote,keep t]]
        omega
      simp [holeAt,vote,t]
    have r0 (x) : K x * vote L x j * vote L x j = g x := by
      simp only [g,vote];split <;> simp
    rw [subtotal,funext diag,census_mul,funext r0] at r
    have p := pin g j
    have u (x) : (if axis x j=none then allAt j g x else 0) = 4*q x := by
      have e (a) : g (put x j a) = g x := by
        by_cases b : serves L j x
        · simp [g,f.s.closed x j b,vote,b,keep b]
        have v : ¬serves L j (put x j a) := fun t => b (by
          simpa only [put_twice,put_back] using keep t (axis x j))
        simp [g,vote,v,b]
      simp only [allAt,sum4,sum3,e,q]
      split <;> omega
    rw [funext u,census_mul] at p
    unfold lines;omega
  let base := put x₀ j none
  let dlt (x) := if x=base then q x else 0
  let F (x) := if x=base then 0 else q x
  have split (x) : dlt x + F x = q x := by unfold dlt F;split <;> omega
  have ct := congrArg (census 1 1) (funext split)
  rw [census_add,row] at ct
  have one : census 1 1 dlt=1 := by
    have t (x) : dlt x = if x=base then 1 else 0 := by
      by_cases e : x=base
      · subst x
        simp [dlt,base,q,axis_put_self,g,f.s.closed _ _ X.g,vote,keep X.g,show K x₀=1 by have := f.s.binary x₀;have := X.n;omega]
      simp [e,dlt]
    rw [funext t]
    exact chart_point base
  have test (x) (v : allAt k F x ≠ 0) : allAt k F x = 2 := by
    obtain ⟨t,r⟩ := any_nonzero _ _ _ v
    have notb : put x k t ≠ base := fun e => r (by simp [F,e])
    have m : q (put x k t) ≠ 0 := by simpa [F,notb] using r
    let y := put x k t
    have n : K y ≠ 0 := by intro c; unfold y at c; simp [q,g,c] at m
    have p : axis y j = none := by
      apply Classical.byContradiction;intro c;unfold y at c;simp [q,c] at m
    have b : serves L j y := by
      apply Classical.byContradiction;intro c;unfold y at c;simp [q,g,vote,c] at m
    have z0 : put y j none ≠ base := by rw [←p,put_back];exact notb
    have full := plain f X ne ck n z0 b
    let A (u) := vote L (put y j u) k
    obtain ⟨b',c,u,d,e,r0⟩ := arrange A (axis y₀ j)
    have h : A (axis y₀ j) ≤ 1 := by unfold A vote; split <;> decide
    have len : sum4 A=2 := full
    rw [←r0] at len
    have z : serves L k (put y j u) := by
      apply Classical.byContradiction;intro off
      have : A u=0 := ite_eq_right off;omega
    have s0 : put (put y j u) k none ≠ put y₀ k none := by
      intro r
      have w := congrArg (fun t => axis t j) r
      simp only [axis_put_other _ _ _ _ ne,axis_put_self] at w
      have l := Refine.unique r0
      simp at l; grind
    have ny : K (put y j u) ≠ 0 := by rw [f.s.closed _ _ b];exact n
    have hits := plain f Y (Ne.symm ne) cj ny s0 z
    have ok (a) : put y k a ≠ base := by
      intro t
      have b0 := shift (L:=L) y ne a none
      rw [t,full] at b0
      unfold base at b0
      simp only [Contact.hits,allAt,put_twice] at b0 no;omega
    have part (a) : vote L (put (put y j u) k a) j = F (put y k a) := by
      rw [show F (put y k a) = q (put y k a) from ite_eq_right (ok a)]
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
  let p x := if axis x k=none ∧ allAt k F x ≠ 0 then 1 else 0
  have t (x) : (if axis x k=none then allAt k F x else 0) = 2*p x := by
    by_cases z : allAt k F x=0
    · simp [p,z]
    simp [p,test x z];split <;> decide
  have r := pin F k
  rw [funext t,census_mul] at r
  have lim := margin f.h f.w f.s f.m (by rw [f.z];decide) f.t j cj
  have := f.z
  omega

end Ternary.Active.Refine.Foot.Offset.SurgeT.Pair
