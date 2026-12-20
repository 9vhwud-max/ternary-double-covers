import Ternary.CrossCenterDefs

/-! Two specified directions outside the center set.
A common charge is a genuine intersection in the same island. -/
namespace Ternary.Active.Refine.Cascade.Crossing
open Lower Chart
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d}
  {K : Window d → Nat} {a x : Window d}

def pairCenter (L : List (Box d)) (K : Window d → Nat) (j k b : Fin d) :=
  Used L K b ∧ b ≠ j ∧ b ≠ k

def Pairing (L : List (Box d)) (K : Window d → Nat) (j k : Fin d) (x : Window d) :=
  0 < count L x ∧ allAt j (sent L (pairCenter L K j k) j j) x = 1 ∧
    allAt k (sent L (pairCenter L K j k) j k) x = 1

noncomputable def pairWeight (L : List (Box d)) (K : Window d → Nat)
    (j k : Fin d) (x : Window d) :=
  if Pairing L K j k x then 5 - crowd L x else 0

theorem pair_slots (u : Used L K j) (v : Used L K k) (ne : j ≠ k) :
    slots (pairCenter L K j k) + 1 + 1 = width L K := by
  have e (l) : (if pairCenter L K j k l then 1 else 0) +
      (if l=j then 1 else 0) + (if l=k then 1 else 0) = if Used L K l then 1 else 0 := by
    by_cases p : l=j
    · subst l; simp [pairCenter,u,ne]
    by_cases q : l=k
    · subst l; simp [pairCenter,v,p]
    simp [pairCenter,p,q]
  have h := congrArg sumI (funext e)
  rw [sumI_add,sumI_add,sumI_delta,sumI_delta] at h
  exact h

theorem pair_load (m : K x ≠ 0) (ne : j ≠ k) :
    loadP L (pairCenter L K j k) j x =
      allAt j (sent L (pairCenter L K j k) j j) x +
      allAt k (sent L (pairCenter L K j k) j k) x := by
  let C := pairCenter L K j k
  let f (l) := allAt l (sent L C j l) x
  have e (l) : f l = f j * (if l=j then 1 else 0) + f k * (if l=k then 1 else 0) := by
    by_cases p : l=j
    · subst l; simp [ne]
    by_cases q : l=k
    · subst l; simp [p]
    have z : f l = 0 := by
      apply Classical.byContradiction; intro b
      obtain ⟨a,h⟩ := sent_serves (L:=L) (j:=j) (k:=l) (x:=x) (C:=C) b
      exact h ⟨⟨x,m,a⟩,p,q⟩
    simp [z,p,q]
  change sumI f = f j + f k
  conv => lhs; rw [funext e]
  rw [sumI_add,sumI_mul,sumI_mul,sumI_delta,sumI_delta,Nat.mul_one,Nat.mul_one]

theorem pair_crowd (m : K x ≠ 0) (ne : j ≠ k) (p : Pairing L K j k x) :
    loadC L (pairCenter L K j k) x + 2 = crowd L x := by
  have a := (sent_serves (show allAt j (sent L (pairCenter L K j k) j j) x ≠ 0 by rw [p.2.1]; decide)).1
  have b := (sent_serves (show allAt k (sent L (pairCenter L K j k) j k) x ≠ 0 by rw [p.2.2]; decide)).1
  have e (l) : central L (pairCenter L K j k) x l +
      (if l=j then 1 else 0) + (if l=k then 1 else 0) = vote L x l := by
    by_cases r : l=j
    · subst l; simp [central,pairCenter,ne,vote,a]
    by_cases q : l=k
    · subst l; simp [central,pairCenter,r,vote,b]
    by_cases t : serves L l x
    · simp [central,pairCenter,r,q,show Used L K l from ⟨x,m,t⟩]
    simp [central,r,q,vote,t]
  have h := congrArg sumI (funext e)
  rw [sumI_add,sumI_add,sumI_delta,sumI_delta] at h
  exact h

theorem pair_excess (cov : Double L) (m : K x ≠ 0) (ne : j ≠ k) :
    excess L (pairCenter L K j k) j x = pairWeight L K j k x := by
  let C := pairCenter L K j k
  have u := sent_unit (C:=C) (j:=j) cov j x
  have v := sent_unit (C:=C) (j:=j) cov k x
  unfold excess pairWeight
  rw [pair_load m ne]
  by_cases a : Pairing L K j k x
  · have h := pair_crowd m ne a
    rw [ite_eq_left a,a.2.1,a.2.2,occupied,ite_eq_right (Nat.ne_of_gt a.1)]
    simp only [Nat.one_mul]; omega
  rw [ite_eq_right a]
  by_cases b : count L x = 0
  · simp [occupied,b]
  have q : allAt j (sent L C j j) x + allAt k (sent L C j k) x ≤ 1 := by
    apply Nat.le_of_not_lt; intro pos
    unfold C at u v pos
    exact a ⟨by omega,by omega,by omega⟩
  rw [Nat.sub_eq_zero_of_le q,Nat.mul_zero,Nat.mul_zero]

theorem pair_serves (p : Pairing L K j k x) : serves L j x ∧ serves L k x := by
  exact ⟨(sent_serves (show allAt j (sent L (pairCenter L K j k) j j) x ≠ 0
    by rw [p.2.1]; decide)).1,
    (sent_serves (show allAt k (sent L (pairCenter L K j k) j k) x ≠ 0
    by rw [p.2.2]; decide)).1⟩

private theorem at_issuer (s : Island L K a i) (m : K x ≠ 0)
    (p : serves L j x) (z : count L x = 0) (b : rank L k = rank L i)
    (o : field L k x % 2 = 1) : serves L k x := by
  have a := same_rank s (j:=j) ⟨x,m,p⟩
  exact ⟨⟨o,fun t h => by rw [b,←a]; exact p.1.2 t h⟩,axis x k,by rw [put_back,z]⟩

theorem pair_witness (s : Island L K a i) (m : K x ≠ 0)
    (ne : j ≠ k) (p : Pairing L K j k x) :
    ∃ u v, K (put x j u) ≠ 0 ∧ K (put x k v) ≠ 0 ∧
      Lone L i j (put x j u) ∧
      count L (put x k v) = 0 ∧ field L k (put x k v) % 2 = 1 ∧
      (∀ t, rank L t = rank L i → field L t (put x k v) % 2 = 1 → t = j ∨ t = k) ∧
      field L k (put x j u) % 2 = 0 ∧ changes L j k := by
  let C := pairCenter L K j k
  obtain ⟨u,zj,_,pj,one⟩ := sent_origin
    (show allAt j (sent L C j j) x ≠ 0 by rw [p.2.1]; decide)
  obtain ⟨v,zk,bk,pk,_⟩ := sent_origin
    (show allAt k (sent L C j k) x ≠ 0 by rw [p.2.2]; decide)
  obtain ⟨hj,hk⟩ := pair_serves p
  have mj : K (put x j u) ≠ 0 := by rw [s.closed _ _ hj]; exact m
  have mk : K (put x k v) ≠ 0 := by rw [s.closed _ _ hk]; exact m
  have sole (t) (g : rank L t = rank L i) (o : field L t (put x j u) % 2 = 1) : t=j := by
    have r := at_issuer s mj pj zj g o
    apply Classical.byContradiction; intro h
    have e (l) : (if l=j then 1 else 0) + (if l=t then 1 else 0) ≤ vote L (put x j u) l := by
      by_cases z : l=j
      · subst l; simp [vote,pj,Ne.symm h]
      by_cases q : l=t
      · subst l; simp [vote,r,h]
      simp [z,q]
    have y := sumI_mono e
    rw [sumI_add,sumI_delta,sumI_delta] at y
    have e := Nat.le_trans y (Nat.le_of_eq (one rfl))
    omega
  have two (t) (g : rank L t = rank L i) (o : field L t (put x k v) % 2 = 1) :
      t=j ∨ t=k := by
    have r := at_issuer s mk pk zk g o
    by_cases n : t=j
    · exact .inl n
    exact .inr (Classical.byContradiction (fun h => missing bk r ⟨⟨_,mk,r⟩,n,h⟩))
  have z : field L k (put x j u) % 2 ≠ 1 := fun t =>
    ne (sole k (same_rank s (j:=k) ⟨x,m,hk⟩) t).symm
  exact ⟨u,v,mj,mk,⟨zj,pj.1.1,sole⟩,zk,pk.1.1,two,by omega,
    x,u,hj.1.1,fun e => z (e.trans hk.1.1)⟩

end Ternary.Active.Refine.Cascade.Crossing
