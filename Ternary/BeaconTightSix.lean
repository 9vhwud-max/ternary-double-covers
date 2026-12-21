import Ternary.BeaconTightTap
namespace Ternary.Active.Refine.Foot.Offset.BeaconT
open Chart Lower Corner Cascade Toll Toll.Contact RG High RingTight SpanT FoldT
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k l : Fin d}
set_option maxHeartbeats 1000000


private theorem sixPoints (W : Window d → Nat) (a b c d0 e f : Window d)
    (ab : a≠b) (ac : a≠c) (ad0 : a≠d0) (ae : a≠e) (af : a≠f)
    (bc : b≠c) (bd0 : b≠d0) (be : b≠e) (bf : b≠f) (cd0 : c≠d0)
    (ce : c≠e) (cf : c≠f) (d0e : d0≠e) (d0f : d0≠f) (ef : e≠f)
    :
    W a + W b + W c + W d0 + W e + W f ≤ census 1 1 W := by
  have r (x) :
      W a*(if x=a then 1 else 0)+W b*(if x=b then 1 else 0)+W c*(if x=c then 1 else 0)+
      W d0*(if x=d0 then 1 else 0)+W e*(if x=e then 1 else 0)+W f*(if x=f then 1 else 0) ≤ W x := by
    by_cases t : x=a
    · subst x;simp [ab,ac,ad0,ae,af]
    rw [ite_eq_right t]
    by_cases t : x=b
    · subst x;simp [bc,bd0,be,bf]
    rw [ite_eq_right t]
    by_cases t : x=c
    · subst x;simp [cd0,ce,cf]
    rw [ite_eq_right t]
    by_cases t : x=d0
    · subst x;simp [d0e,d0f]
    rw [ite_eq_right t]
    by_cases t : x=e
    · subst x;simp [ef]
    rw [ite_eq_right t]
    by_cases t : x=f
    · subst x;simp
    rw [ite_eq_right t]
    simp
  have := census_mono 1 1 r
  simp only [census_add,census_mul,SurgeT.Pair.chart_point,Nat.mul_one] at this;exact this

theorem sixCorners (f : Core L K a i j) (b : Bare L K a i j x) (c : Bare L K a i j y)
    (ne : x≠y) (A : Fin d → Fin d → Nat)
    (ok : ∀ k l, k≠l → dims L i j k=1 → dims L i j l=1 → A k l=0 → good L K k l) :
    6 ≤ subtotal K (SurgeT.hot L) + sumI (fun j => sumI (A j)) := by
  obtain ⟨k,l,kl,dk,dl⟩ := twoAxes f b c ne
  obtain ⟨m,n,em,en,mk,ml,nk,nl,nm,rest⟩ :=
    others (dims L i j) (dim_bit _ _ _) f.dim_sum k l (dim b c dk) (dim b c dl) kl
  have dn := change f b c kl dk dl em mk ml rest
  have dm := change f b c kl dk dl en nk nl (fun t a b c d => rest t a b d c)
  have w0 := atLeast f b c kl mk ml nk nl nm dk dl dm dn
    (fun t ak al am an => rest t ak al am an) A ok
  have w1 := atLeast f b c nm (Ne.symm nl) (Ne.symm ml) (Ne.symm nk) (Ne.symm mk) kl dn dm dl dk
    (fun t an am al ak => rest t ak al am an) A ok
  have w2 := atLeast f b c (Ne.symm mk) (Ne.symm kl) (Ne.symm ml) nk nm nl dk dm dl dn
    (fun t ak am al an => rest t ak al am an) A ok
  have w3 := atLeast f b c nl (Ne.symm nm) ml (Ne.symm nk) kl (Ne.symm mk) dn dl dm dk
    (fun t an al am ak => rest t ak al am an) A ok
  have w4 := atLeast f b c (Ne.symm nk) (Ne.symm kl) (Ne.symm nl) mk (Ne.symm nm) ml dk dn dl dm
    (fun t ak an al am => rest t ak al am an) A ok
  have w5 := atLeast f b c ml nm nl (Ne.symm mk) kl (Ne.symm nk) dm dl dn dk
    (fun t am al an ak => rest t ak al am an) A ok
  have t := four (fun j => sumI (A j)) kl mk ml nk nl nm
  have := four (A k) kl mk ml nk nl nm
  have := four (A l) kl mk ml nk nl nm
  have := four (A m) kl mk ml nk nl nm
  have := four (A n) kl mk ml nk nl nm
  have ct : census 1 1 (tap L K j) = subtotal K (SurgeT.hot L) := pin _ j
  suffices h : tap L K j (swap x y k l) + tap L K j (swap x y n m) + tap L K j (swap x y k m) + tap L K j (swap x y n l) + tap L K j (swap x y k n) + tap L K j (swap x y m l) ≤ census 1 1 (tap L K j) by omega
  apply sixPoints
  · intro eq
    have bad := congrArg (fun z => axis z k) eq
    change axis (swap x y k l) k = axis (swap x y n m) k at bad
    unfold swap at bad
    rw [axis_put_other _ _ _ _ (Ne.symm kl),axis_put_self,axis_put_other _ _ _ _ mk,axis_put_other _ _ _ _ nk] at bad
    exact dk bad
  · intro eq
    have bad := congrArg (fun z => axis z l) eq
    change axis (swap x y k l) l = axis (swap x y k m) l at bad
    unfold swap at bad
    rw [axis_put_self,axis_put_other _ _ _ _ ml,axis_put_other _ _ _ _ kl] at bad
    exact dl bad
  · intro eq
    have bad := congrArg (fun z => axis z k) eq
    change axis (swap x y k l) k = axis (swap x y n l) k at bad
    unfold swap at bad
    rw [axis_put_other _ _ _ _ (Ne.symm kl),axis_put_self,axis_put_other _ _ _ _ (Ne.symm kl),axis_put_other _ _ _ _ nk] at bad
    exact dk bad
  · intro eq
    have bad := congrArg (fun z => axis z l) eq
    change axis (swap x y k l) l = axis (swap x y k n) l at bad
    unfold swap at bad
    rw [axis_put_self,axis_put_other _ _ _ _ nl,axis_put_other _ _ _ _ kl] at bad
    exact dl bad
  · intro eq
    have bad := congrArg (fun z => axis z k) eq
    change axis (swap x y k l) k = axis (swap x y m l) k at bad
    unfold swap at bad
    rw [axis_put_other _ _ _ _ (Ne.symm kl),axis_put_self,axis_put_other _ _ _ _ (Ne.symm kl),axis_put_other _ _ _ _ mk] at bad
    exact dk bad
  · intro eq
    have bad := congrArg (fun z => axis z n) eq
    change axis (swap x y n m) n = axis (swap x y k m) n at bad
    unfold swap at bad
    rw [axis_put_other _ _ _ _ (Ne.symm nm),axis_put_self,axis_put_other _ _ _ _ (Ne.symm nm),axis_put_other _ _ _ _ (Ne.symm nk)] at bad
    exact dn bad
  · intro eq
    have bad := congrArg (fun z => axis z m) eq
    change axis (swap x y n m) m = axis (swap x y n l) m at bad
    unfold swap at bad
    rw [axis_put_self,axis_put_other _ _ _ _ (Ne.symm ml),axis_put_other _ _ _ _ nm] at bad
    exact dm bad
  · intro eq
    have bad := congrArg (fun z => axis z m) eq
    change axis (swap x y n m) m = axis (swap x y k n) m at bad
    unfold swap at bad
    rw [axis_put_self,axis_put_other _ _ _ _ nm,axis_put_other _ _ _ _ (Ne.symm mk)] at bad
    exact dm bad
  · intro eq
    have bad := congrArg (fun z => axis z n) eq
    change axis (swap x y n m) n = axis (swap x y m l) n at bad
    unfold swap at bad
    rw [axis_put_other _ _ _ _ (Ne.symm nm),axis_put_self,axis_put_other _ _ _ _ (Ne.symm nl),axis_put_other _ _ _ _ (Ne.symm nm)] at bad
    exact dn bad
  · intro eq
    have bad := congrArg (fun z => axis z k) eq
    change axis (swap x y k m) k = axis (swap x y n l) k at bad
    unfold swap at bad
    rw [axis_put_other _ _ _ _ mk,axis_put_self,axis_put_other _ _ _ _ (Ne.symm kl),axis_put_other _ _ _ _ nk] at bad
    exact dk bad
  · intro eq
    have bad := congrArg (fun z => axis z m) eq
    change axis (swap x y k m) m = axis (swap x y k n) m at bad
    unfold swap at bad
    rw [axis_put_self,axis_put_other _ _ _ _ nm,axis_put_other _ _ _ _ (Ne.symm mk)] at bad
    exact dm bad
  · intro eq
    have bad := congrArg (fun z => axis z k) eq
    change axis (swap x y k m) k = axis (swap x y m l) k at bad
    unfold swap at bad
    rw [axis_put_other _ _ _ _ mk,axis_put_self,axis_put_other _ _ _ _ (Ne.symm kl),axis_put_other _ _ _ _ mk] at bad
    exact dk bad
  · intro eq
    have bad := congrArg (fun z => axis z l) eq
    change axis (swap x y n l) l = axis (swap x y k n) l at bad
    unfold swap at bad
    rw [axis_put_self,axis_put_other _ _ _ _ nl,axis_put_other _ _ _ _ kl] at bad
    exact dl bad
  · intro eq
    have bad := congrArg (fun z => axis z n) eq
    change axis (swap x y n l) n = axis (swap x y m l) n at bad
    unfold swap at bad
    rw [axis_put_other _ _ _ _ (Ne.symm nl),axis_put_self,axis_put_other _ _ _ _ (Ne.symm nl),axis_put_other _ _ _ _ (Ne.symm nm)] at bad
    exact dn bad
  · intro eq
    have bad := congrArg (fun z => axis z k) eq
    change axis (swap x y k n) k = axis (swap x y m l) k at bad
    unfold swap at bad
    rw [axis_put_other _ _ _ _ nk,axis_put_self,axis_put_other _ _ _ _ (Ne.symm kl),axis_put_other _ _ _ _ mk] at bad
    exact dk bad

end Ternary.Active.Refine.Foot.Offset.BeaconT
