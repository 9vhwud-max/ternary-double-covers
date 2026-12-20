import Ternary.ContactGainEqual
namespace Ternary.Active.Refine.Foot.Offset.Toll.Contact
open Chart Lower Corner Cascade
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x : Window d} {i j k : Fin d}

theorem middle (h : Double L) (w : Five L) (s : Island L K a i) (t : Exception L K x j)
    (ns : ∀ y, K y ≠ 0 → single L y = 0) (u : Cut) (p : u ≠ axis x j) :
    count L (put x j u)=2 ∧ 3 ≤ crowd L (put x j u) ∧ 5 ≤ sumI (component L i) := by
  let y := put x j u
  have n : K y ≠ 0 := by unfold y; rw [s.closed x j t.dir]; exact t.has
  have z : count L y ≠ 0 := by
    intro e
    have o := odd_unique h j x t.dir.1.1
    obtain ⟨b,c,f,_,_,r⟩ := arrange (fun _ => 0) (axis x j)
    rw [allAt,←r,put_back,show emptyAt L x=1 by simp [emptyAt,t.hole]] at o
    have opt : u=b ∨ u=c ∨ u=f := by
      let A (v : Cut) := if u=v then 1 else 0
      have q := r A
      have m : sum4 A=1 := by
        cases u with
        | none => simp [sum4,sum3,A]
        | some a =>
          rcases (by omega : a=0 ∨ a=1 ∨ a=2) with rfl|rfl|rfl <;> simp [sum4,sum3,A]
      rw [m] at q
      unfold A at q; split at q <;> grind
    have v : emptyAt L (put x j u) = 1 := ite_eq_left e
    rcases opt with rfl|rfl|rfl <;> omega
  obtain ⟨k,jk,g⟩ : ∃ k, j ≠ k ∧ serves L k y := by
    apply Classical.byContradiction; intro no
    have r (k) : vote L y k ≤ if k=j then 1 else 0 := by
      by_cases kj : k=j
      · rw [ite_eq_left kj]; unfold vote; split <;> decide
      simp [vote,kj,show ¬serves L k y from fun v => no ⟨k,Ne.symm kj,v⟩]
    have g := sumI_mono r
    rw [sumI_delta] at g
    have o := ns y n
    simp [single,show 0<count L y by omega,crowd,g] at o
  obtain ⟨v,hv⟩ := g.2
  have ne : put y k v ≠ x := by
    intro e; have eq := congrArg (fun a => axis a j) e
    simp only [y,axis_put_other _ _ _ _ (Ne.symm jk),axis_put_self] at eq; contradiction
  have b := t.other _ _ (by rw [s.closed _ _ g]; exact n) hv (keep g v) ne
  have eq : v = none := (axis_put_self _ _ _).symm.trans b.1.2.1
  subst v
  have l : axis y k ≠ none := by intro e; rw [←e,put_back] at hv; contradiction
  have d : edge L K k y=1 := by
    rw [edge,ite_eq_right l]
    exact ite_eq_left ⟨by rw [s.closed _ _ g]; exact n,b⟩
  have m := sumI_ge (fun l => edge L K l y) k
  rw [d] at m
  have a := band w s (show V L K y ≠ 0 from Nat.ne_of_gt m)
  exact ⟨a.2.1,by change 3 ≤ crowd L y; omega,(relation s (show edge L K k y ≠ 0 by omega)).2.2⟩

theorem spread (h : Double L) (w : Five L) (s : Island L K a i) (t : Exception L K x j)
    (ten : 10 ≤ allAt j (crowd L) x) (large : 5 ≤ sumI (component L i)) :
    allAt j (crowd L) x=12 ∧ sumI (rival L j x)=4 := by
  have r := (fixed_outside s.direction (s.connected x t.has)).2 j t.dir
  have id : sumI (fun k => hits L j k x) = allAt j (crowd L) x := by
    simp only [hits,allAt,sum4,sum3,crowd,sumI_add]
  have self : hits L j j x=4 := by
    simp [hits,allAt,sum4,sum3,vote,keep t.dir]
  obtain ⟨k,jk,ck,g⟩ : ∃ k, j ≠ k ∧ component L i k ≠ 0 ∧ 2 ≤ hits L j k x := by
    apply Classical.byContradiction; intro no
    have b (k) : hits L j k x ≤ component L i k + 3*(if k=j then 1 else 0) := by
      by_cases kj : k=j
      · subst k; simp [self,component,same_component r.symm]
      by_cases ck : component L i k = 0
      · have zero (u) : ¬serves L k (put x j u) := by
          intro e
          have a := Nat.le_antisymm ((keep t.dir u).1.2 k e.1.1) (e.1.2 j (keep t.dir u).1.1)
          have : component L i k = 1 := ite_eq_left (same_component (r.symm.trans a))
          omega
        simp [hits,allAt,sum4,sum3,vote,zero]
      have lt : ¬2 ≤ hits L j k x := fun y => no ⟨k,Ne.symm kj,ck,y⟩
      omega
    have m := sumI_mono b
    rw [sumI_add,sumI_mul,sumI_delta,id] at m
    have := w i; omega
  have lo (l) : 2*component L i l + 2*(if l=j then 1 else 0) ≤ hits L j l x := by
    by_cases jl : j=l
    · subst l; simp [self,component,same_component r.symm]
    rw [ite_eq_right (Ne.symm jl),Nat.mul_zero,Nat.add_zero]
    by_cases cl : component L i l=0
    · simp [cl]
    have e : component L i l=1 := by unfold component at cl ⊢; split <;> grind
    rw [e,same h w s t jl jk (r.trans (rank_eq cl)) (r.trans (rank_eq ck))]
    exact g
  have p := sumI_mono lo
  rw [sumI_add,sumI_mul,sumI_mul,sumI_delta,id] at p
  have u := Refine.pressure x t.dir t.hole
  have := competitors x t.dir
  have := w j
  have := t.solo
  omega

theorem strain (h : Double L) (w : Five L) (s : Island L K a i) (t : Exception L K x j)
    (ns : ∀ y, K y ≠ 0 → single L y = 0) :
    strained L j x := by
  obtain ⟨b,c,f,r,m,q⟩ := arrange (fun u => crowd L (put x j u)) (axis x j)
  have d := unique q
  have no := d
  simp only [List.nodup_cons,List.mem_cons,not_or] at no
  obtain ⟨zb,lb,size⟩ := middle h w s t ns b (Ne.symm no.1.1)
  obtain ⟨zc,lc,_⟩ := middle h w s t ns c (Ne.symm no.1.2.1)
  obtain ⟨zf,lf,_⟩ := middle h w s t ns f (Ne.symm no.1.2.2.1)
  have eq : allAt j (crowd L) x = 1 + (crowd L (put x j b)+crowd L (put x j c)+crowd L (put x j f)) := by
    rw [allAt,←q,put_back,t.solo]
  have e := spread h w s t (by omega) size
  refine ⟨t.dir,t.hole,t.solo,e.2,axis x j,b,c,f,d,by simp only [put_back,t.hole],zb,zc,zf,
    by simp only [put_back,t.solo],?_⟩
  dsimp only; unfold pattern; omega

end Ternary.Active.Refine.Foot.Offset.Toll.Contact
