import Ternary.BeaconTightCost
namespace Ternary.Active.Refine.Foot.Offset.BeaconT
open Chart Lower Corner Cascade Toll Toll.Contact RG High RingTight SpanT FoldT
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k l : Fin d}
set_option maxHeartbeats 1000000


theorem four (F : Fin d → Nat) {k l m n : Fin d}
    (kl : k≠l) (mk : m≠k) (ml : m≠l) (nk : n≠k) (nl : n≠l) (nm : n≠m) :
    F k + F l + F m + F n ≤ sumI F := by
  have t (r) : F k*(if r=k then 1 else 0)+F l*(if r=l then 1 else 0)+
      F m*(if r=m then 1 else 0)+F n*(if r=n then 1 else 0) ≤ F r := by
    by_cases e : r=k
    · subst r;simp [kl,Ne.symm mk,Ne.symm nk]
    rw [ite_eq_right e]
    by_cases e : r=l
    · subst r;simp [Ne.symm ml,Ne.symm nl]
    rw [ite_eq_right e]
    by_cases e : r=m
    · subst r;simp [Ne.symm nm]
    rw [ite_eq_right e]
    by_cases e : r=n
    · subst r;simp
    simp [e]
  have r := sumI_mono t
  simp only [sumI_add,sumI_mul,sumI_delta,Nat.mul_one] at r;exact r

noncomputable def tap (L : List (Box d)) (K : Window d → Nat) (j : Fin d) (x : Window d) :=
  if axis x j=none then allAt j (fun z => K z * SurgeT.hot L z) x else 0

noncomputable def swap (x y : Window d) (k l : Fin d) := put (put x k (axis y k)) l (axis y l)

theorem atLeast (f : Core L K a i j) (b : Bare L K a i j x) (c : Bare L K a i j y)
    {m n : Fin d}
    (kl : k≠l) (mk : m≠k) (ml : m≠l) (nk : n≠k) (nl : n≠l) (nm : n≠m)
    (dk : axis y k≠axis x k) (dl : axis y l≠axis x l)
    (dm : axis y m≠axis x m) (dn : axis y n≠axis x n)
    (rest : ∀ t, t≠k → t≠l → t≠m → t≠n → dims L i j t=0)
    (A : Fin d → Fin d → Nat)
    (ok : ∀ k l, k≠l → dims L i j k=1 → dims L i j l=1 → A k l=0 → good L K k l) :
    1 ≤ tap L K j (swap x y k l) + A k l + A m n := by
  by_cases sk : A k l=0
  case neg => omega
  by_cases sm : A m n=0
  case neg => omega
  have ek := dim b c dk
  have el := dim b c dl
  have em := dim b c dm
  have en := dim b c dn
  let z := swap x y k l
  have dual : z=swap y x m n := by
    apply SurgeT.Pair.ext_row;intro r
    unfold z swap
    by_cases e : r=k
    · subst r;rw [axis_put_other _ _ _ _ (Ne.symm kl),axis_put_self,
        axis_put_other _ _ _ _ nk,axis_put_other _ _ _ _ mk]
    by_cases g : r=l
    · subst r;rw [axis_put_self,axis_put_other _ _ _ _ nl,axis_put_other _ _ _ _ ml]
    rw [axis_put_other _ _ _ _ (Ne.symm g),axis_put_other _ _ _ _ (Ne.symm e)]
    by_cases p : r=m
    · subst r;rw [axis_put_other _ _ _ _ nm,axis_put_self]
    by_cases q : r=n
    · subst r;rw [axis_put_self]
    rw [axis_put_other _ _ _ _ (Ne.symm q),axis_put_other _ _ _ _ (Ne.symm p)]
    have a := rest r e g p q
    have u := b.p r; have v := c.p r
    rw [ite_eq_left a] at u v;exact u.trans v.symm
  have zz : holeAt L K j z ≠ 0 :=
    f.corner b ek el kl (ord c ek) (ord c el) dk dl
  obtain ⟨nz,hz,g⟩ := in_hole zz
  obtain ⟨t,p,q⟩ := f.all nz g ek em hz
  have h := f.closed nz g t
  have u : serves L l (put z j t) := f.co b ek el kl (ok _ _ kl ek el sk) (ord c ek) dk
    (v:=axis y l) h p
  have v : serves L n (put z j t) := by
    rw [dual] at q h ⊢
    exact f.co c em en (Ne.symm nm) (ok _ _ (Ne.symm nm) em en sm) (ord b em) (Ne.symm dm)
      (v:=axis x n) h q
  have w : crowd L (put z j t)=5 := by
    have low (r) : component L i r ≤ vote L (put z j t) r := by
      by_cases e : r=j
      · subst r;simp [vote,keep g,f.cj]
      by_cases a : r=k
      · subst r;unfold vote;rw [ite_eq_left p,(other ek).2];decide
      by_cases d : r=l
      · subst r;unfold vote;rw [ite_eq_left u,(other el).2];decide
      by_cases g : r=m
      · subst r;unfold vote;rw [ite_eq_left q,(other em).2];decide
      by_cases s : r=n
      · subst r;unfold vote;rw [ite_eq_left v,(other en).2];decide
      have := rest r a d g s
      simp [dims,e] at this
      rw [this];omega
    have a := sumI_mono low
    rw [f.five] at a
    exact Nat.le_antisymm (crowd_size f.w p).2 a
  let F r := K r * SurgeT.hot L r
  have high : F (put z j t)=1 := by
    simp [F,SurgeT.hot,w,show K (put z j t)=1 by have := f.s.binary (put z j t);omega]
  have y : 1 ≤ allAt j F z := by
    simp only [allAt,sum4,sum3]
    cases t with
    | none => omega
    | some r => rcases (show r=0 ∨ r=1 ∨ r=2 by omega) with rfl|rfl|rfl <;>omega
  change 1 ≤ tap L K j z + _ + _
  rw [tap,ite_eq_left (f.star nz hz g)]
  exact Nat.le_trans y (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

end Ternary.Active.Refine.Foot.Offset.BeaconT
