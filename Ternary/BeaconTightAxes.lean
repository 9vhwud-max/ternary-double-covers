import Ternary.BeaconTightCorner
namespace Ternary.Active.Refine.Foot.Offset.BeaconT
open Chart Lower Corner Cascade Toll Toll.Contact RG High RingTight SpanT FoldT
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k l : Fin d}
set_option maxHeartbeats 1000000


theorem others (F : Fin d → Nat) (bit : ∀ k, F k ≤ 1) (size : sumI F=4)
    (k l : Fin d) (ek : F k=1) (el : F l=1) (kl : k≠l) :
    ∃ m n, F m=1 ∧ F n=1 ∧ m≠k ∧ m≠l ∧ n≠k ∧ n≠l ∧ n≠m ∧
      ∀ t, t≠k → t≠l → t≠m → t≠n → F t=0 := by
  obtain ⟨m,em,mk,ml⟩ : ∃ t, F t=1 ∧ t≠k ∧ t≠l := by
    apply Classical.byContradiction;intro h
    have b (t) : F t ≤ (if t=k then 1 else 0)+(if t=l then 1 else 0) := by
      have := bit t
      apply Nat.le_of_not_lt;intro lo
      split at lo <;>split at lo <;>first | omega | exact False.elim (h ⟨t,by omega,by assumption,by assumption⟩)
    have := sumI_mono b
    rw [sumI_add,sumI_delta,sumI_delta] at this;omega
  obtain ⟨n,en,nk,nl,nm⟩ : ∃ t, F t=1 ∧ t≠k ∧ t≠l ∧ t≠m := by
    apply Classical.byContradiction;intro h
    have b (t) : F t ≤ (if t=k then 1 else 0)+(if t=l then 1 else 0)+(if t=m then 1 else 0) := by
      have := bit t
      apply Nat.le_of_not_lt;intro lo
      split at lo <;>split at lo <;>split at lo <;>first | omega | exact False.elim (h ⟨t,by omega,by assumption,by assumption,by assumption⟩)
    have := sumI_mono b
    rw [sumI_add,sumI_add,sumI_delta,sumI_delta,sumI_delta] at this;omega
  refine ⟨m,n,em,en,mk,ml,nk,nl,nm,?_⟩
  intro t tk tl tm tn
  have b (r) : (if r=k then 1 else 0)+(if r=l then 1 else 0)+(if r=m then 1 else 0)+
      (if r=n then 1 else 0)+F t*(if r=t then 1 else 0) ≤ F r := by
    by_cases z : r=t
    · subst r;simp [tk,tl,tm,tn]
    rw [ite_eq_right z]
    by_cases z : r=k
    · subst r;simp [ek,kl,Ne.symm mk,Ne.symm nk]
    rw [ite_eq_right z]
    by_cases z : r=l
    · subst r;simp [el,Ne.symm ml,Ne.symm nl]
    rw [ite_eq_right z]
    by_cases z : r=m
    · subst r;simp [em,Ne.symm nm]
    rw [ite_eq_right z]
    by_cases z : r=n
    · subst r;simp [en]
    simp [z]
  have := sumI_mono b
  simp only [sumI_add,sumI_mul,sumI_delta,size] at this;omega

theorem twoAxes (f : Core L K a i j) (b : Bare L K a i j x) (c : Bare L K a i j y) (ne : x≠y) :
    ∃ k l, k≠l ∧ axis y k≠axis x k ∧ axis y l≠axis x l := by
  obtain ⟨k,diff⟩ : ∃ k, axis y k≠axis x k := by
    apply Classical.byContradiction;intro h
    exact ne (SurgeT.Pair.ext_row _ _ (fun k => Classical.byContradiction fun t => h ⟨k,Ne.symm t⟩))
  apply Classical.byContradiction;intro h
  have e : dims L i j k=1 := by
    have a := b.p k;have d := c.p k;have := dim_bit L i j k
    split at a <;>split at d <;> first | omega | exact False.elim (diff (d.trans a.symm))
  obtain ⟨l,el,kl⟩ : ∃ l, dims L i j l=1 ∧ k≠l := by
    apply Classical.byContradiction;intro no
    have p (t) : dims L i j t ≤ if t=k then 1 else 0 := by
      have := dim_bit L i j t
      by_cases v : t=k
      · rw [ite_eq_left v];omega
      have : dims L i j t ≠ 1 := fun q => no ⟨t,q,Ne.symm v⟩
      rw [ite_eq_right v];omega
    have z := sumI_mono p
    rw [f.dim_sum,sumI_delta] at z;omega
  have t : put x k (axis y k)=y := by
    apply SurgeT.Pair.ext_row
    intro r
    by_cases p : k=r
    · subst r;rw [axis_put_self]
    rw [axis_put_other _ _ _ _ p]
    exact Classical.byContradiction (fun u => h ⟨_,_,p,diff,Ne.symm u⟩)
  obtain ⟨v,q⟩ : ∃ v : Fin 3, some v ≠ axis x l := by
    by_cases z : some 0 = axis x l
    · exact ⟨1, by rw [←z];decide⟩
    exact ⟨0,z⟩
  have r := f.corner b e el kl (ord c e) (by simp : some v ≠ none) diff q
  rw [t,f.away c el] at r;contradiction

theorem dim (b : Bare L K a i j x) (c : Bare L K a i j y)
    (d : axis y k≠axis x k) : dims L i j k=1 := by
  have q := b.p k;have r := c.p k;have := dim_bit L i j k
  split at q <;>split at r <;> first | omega | exact False.elim (d (r.trans q.symm))

theorem change (f : Core L K a i j) (b : Bare L K a i j x) (c : Bare L K a i j y)
    (kl : k≠l) (dk : axis y k≠axis x k) (dl : axis y l≠axis x l)
    {m n : Fin d} (em : dims L i j m=1)
    (mk : m≠k) (ml : m≠l) (rest : ∀ t, t≠k → t≠l → t≠m → t≠n → dims L i j t=0) :
    axis y n≠axis x n := by
  intro e
  have z : put (put x k (axis y k)) l (axis y l) = put y m (axis x m) := by
    apply SurgeT.Pair.ext_row
    intro t
    by_cases h : k=t
    · subst t
      rw [axis_put_other _ _ _ _ (Ne.symm kl),axis_put_self]
      rw [axis_put_other _ _ _ _ mk]
    by_cases r : l=t
    · subst t;rw [axis_put_self,axis_put_other _ _ _ _ ml]
    rw [axis_put_other _ _ _ _ r,axis_put_other _ _ _ _ h]
    by_cases q : m=t
    · subst t;rw [axis_put_self]
    rw [axis_put_other _ _ _ _ q]
    by_cases v : n=t
    · subst t;exact e.symm
    have u := rest t (Ne.symm h) (Ne.symm r) (Ne.symm q) (Ne.symm v)
    have a := b.p t;have b := c.p t
    rw [ite_eq_left u] at a b;exact a.trans b.symm
  have ek := dim b c dk
  have el := dim b c dl
  have r := f.corner b ek el kl (ord c ek) (ord c el) dk dl
  rw [z,f.away c em] at r;contradiction

end Ternary.Active.Refine.Foot.Offset.BeaconT
