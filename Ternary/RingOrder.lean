import Ternary.JunctionGlobal

namespace Ternary.Active.Refine.Foot.Offset.Front.HubBox
open Chart Lower Corner Cascade RG SupportCode Carrier Junction
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x : Window d}
  {b c t : Box d}

/-- A cyclic labelling of the actual gold axes, not of an abstract graph. -/
structure Wheel (L : List (Box d)) (x : Window d) (b : Box d)
    (f : Fin 5 → Fin d) : Prop where
  inj : ∀ i j, f i = f j → i=j
  gold : ∀ i, Gold L (f i) x
  arc : ∀ i, serves L (f (i+1)) (flip b x (f i)) ∧
    serves L (f (i+2)) (flip b x (f i))

structure Peak (L : List (Box d)) (x : Window d) (b c : Box d) : Prop where
  cov : Double L
  cap : Five L
  pair : Centre L x b c
  high : 18 < Junction.bill L x
  rb : Regular L x b
  rc : Regular L x c
  qb : Quiet L x b
  qc : Quiet L x c

theorem Peak.five (h : Peak L x b c) : rich L x = 5 := (large_full h.high).1

private theorem pairOut (w : Five L) (n : rich L x = 5) (u : Gold L i x)
    (s : crowd L (flip b x i) = 3) :
    ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ Gold L j x ∧ Gold L k x ∧
      serves L j (flip b x i) ∧ serves L k (flip b x i) := by
  let a := flip b x i
  have get : ∃ j, i ≠ j ∧ serves L j a := by
    apply Classical.byContradiction;intro no
    have m (j) : vote L a j ≤ if j=i then 1 else 0 := by
      unfold vote; split <;> split <;> first | decide | exact (no ⟨j,by grind,by assumption⟩).elim
    have q := sumI_mono m
    rw [sumI_delta] at q
    exact (by omega : ¬(3 ≤ (1:Nat))) (s ▸ (show crowd L (flip b x i) ≤ 1 from q))
  obtain ⟨j,ij,hj⟩ := get
  have get2 : ∃ k, i ≠ k ∧ j ≠ k ∧ serves L k a := by
    apply Classical.byContradiction;intro no
    have m (k) : vote L a k ≤ (if k=i then 1 else 0) + (if k=j then 1 else 0) := by
      unfold vote;split <;> split <;> split <;> first | decide | exact (no ⟨k,by grind,by grind,by assumption⟩).elim
    have q := sumI_mono m
    rw [sumI_add,sumI_delta,sumI_delta] at q
    change crowd L (flip b x i) ≤ _ at q
    omega
  obtain ⟨k,ik,jk,hk⟩ := get2
  exact ⟨j,k,ij,ik,jk,saturated w n u hj,saturated w n u hk,hj,hk⟩

private theorem thirdOut {l : Fin d} (s : crowd L (flip b x i) = 3)
    (u : Gold L i x) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (a : serves L j (flip b x i)) (r : serves L k (flip b x i))
    (il : i ≠ l) (jl : j ≠ l) (kl : k ≠ l) : ¬serves L l (flip b x i) := by
  have self : serves L i (flip b x i) := keep (step_gold u).1 _
  have m (z) : (if z=i then 1 else 0) + (if z=j then 1 else 0) +
      (if z=k then 1 else 0) ≤ vote L (flip b x i) z := by
    unfold vote; split <;> split <;> split <;> split <;> first | decide | grind
  have eq := full_sum m (by rw [sumI_add,sumI_add,sumI_delta,sumI_delta,sumI_delta];exact s.symm) l
  intro h
  simp [vote,h,Ne.symm il,Ne.symm jl,Ne.symm kl] at eq

private theorem eitherWay (h : Peak L x b c) (u : Gold L i x)
    (v : Gold L j x) (ij : i ≠ j) :
    serves L j (flip b x i) ∨ serves L i (flip b x j) := by
  have eq := tournament h.cov h.cap h.pair h.five h.rb h.rc h.qb h.qc u v ij
  unfold vote at eq; split at eq <;> split at eq <;> simp_all

private theorem sortedOut (h : Peak L x b c) (u : Gold L i x) (t : Box d)
    (s : crowd L (flip t x i) = 3) :
    ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ Gold L j x ∧ Gold L k x ∧
      serves L j (flip t x i) ∧ serves L k (flip t x i) ∧ serves L k (flip b x j) := by
  obtain ⟨j,k,ij,ik,jk,v,r,a,m⟩ := pairOut h.cap h.five u s
  rcases eitherWay h v r jk with p|p
  · exact ⟨j,k,ij,ik,jk,v,r,a,m,p⟩
  exact ⟨k,j,ik,ij,jk.symm,r,v,m,a,p⟩

def row5 {α : Type} (a b c d e : α) (i : Fin 5) : α :=
  match i with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e

theorem wheel (h : Peak L x b c) : ∃ f, Wheel L x b f := by
  have nu := h.five
  obtain ⟨i,hi⟩ : ∃ i, Gold L i x := by
    apply Classical.byContradiction;intro no
    have z (i) : ¬Gold L i x := fun g => no ⟨i,g⟩
    simp [rich,z,sumI_zero] at nu
  have deg := (extreme h.cov h.cap h.pair h.high h.rb h.rc h.qb h.qc).2.2
  obtain ⟨j,k,ij,ik,jk,hj,hk,ij',ik',jk'⟩ := sortedOut h hi b (deg i hi).1
  obtain ⟨l,m,il,im,lm,hl,hm,li,mi,lm'⟩ := sortedOut h hi c (deg i hi).2
  have opp := fun {r s} (hr : Gold L r x) (hs : Gold L s x) (rs : r ≠ s) =>
    opposed h.cov h.cap h.pair nu h.rb h.rc h.qb h.qc hr hs rs
  have rev := fun {r s} (hr : Gold L r x) (hs : Gold L s x) (rs : r ≠ s) =>
    opposed h.cov h.cap h.pair.swap nu h.rc h.rb h.qc h.qb hr hs rs
  have dis {r s} (hr : Gold L r x) (ir : i ≠ r)
      (a : serves L r (flip b x i)) (v : serves L s (flip c x i)) : r ≠ s := by
    rintro rfl
    have e := alternate h.cov h.cap h.pair nu h.rb h.rc hi r
    simp [vote,g,hr,a,v,ir.symm] at e
  have jl := dis hj ij ij' li
  have jm := dis hj ij ij' mi
  have kl := dis hk ik ik' li
  have km := dis hk ik ik' mi
  have li' := rev hi hl il li
  have mi' := rev hi hm im mi
  have jL := (eitherWay h hj hl jl).resolve_right
    (thirdOut (deg l hl).1 hl il.symm lm im li' lm' jl.symm ij jm.symm)
  have nk {z : Fin d} := thirdOut (l:=z) (deg k hk).2 hk ik.symm jk.symm ij (opp hi hk ik ik') (opp hj hk jk jk')
  have kL := (eitherWay h hk hl kl).resolve_right (fun p => nk kl il jl (opp hl hk kl.symm p))
  have kM := (eitherWay h hk hm km).resolve_right (fun p => nk km im jm (opp hm hk km.symm p))
  have mJ := (eitherWay h hm hj jm.symm).resolve_right
    (thirdOut (deg j hj).1 hj jk jl kl jk' jL jm km lm)
  have cases5 (a : Fin 5) : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by omega
  refine ⟨row5 i j k l m,?_,?_,?_⟩
  · intro r s
    rcases cases5 r with rfl|rfl|rfl|rfl|rfl <;>
      rcases cases5 s with rfl|rfl|rfl|rfl|rfl <;> simp only [row5] <;> grind
  · intro r;rcases cases5 r with rfl|rfl|rfl|rfl|rfl <;> first | exact hi | exact hj | exact hk | exact hl | exact hm
  · intro r;rcases cases5 r with rfl|rfl|rfl|rfl|rfl
    · exact ⟨ij',ik'⟩
    · exact ⟨jk',jL⟩
    · exact ⟨kL,kM⟩
    · exact ⟨lm',li'⟩
    · exact ⟨mi',mJ⟩

end Ternary.Active.Refine.Foot.Offset.Front.HubBox
