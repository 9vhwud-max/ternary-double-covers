import Ternary.SpanSplit
import Ternary.SpanPay
import Ternary.RingGrid

/-! All split-box payments from the five rotations can be used at once. -/

namespace Ternary.Active.Refine.Foot.Offset.Front.HubBox
open Chart Lower Corner Cascade SupportCode Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x y : Window d}
  {b c e f t s : Box d}

namespace Rim
open Purse

private theorem tri (p : Centre L x b c)
    (rb : Regular L x b) (rc : Regular L x c)
    (qb : Quiet L x b) (qc : Quiet L x c)
    (hi : Gold L i x) (hj : Gold L j x) (hk : Gold L k x)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (u : serves L j (flip b x i)) (v : serves L k (flip b x j))
    (z : serves L i (flip b x k))
    (fan : Fan x y i j k) : Tri L x y := by
  refine ⟨b,c,i,j,k,p,rb,rc,qb,qc,⟨hi,hj,hk,ij,jk,ki,?_,?_,?_⟩,fan⟩
  all_goals simp [vote,u,v,z]

theorem paid (cov : Double L) (w : Five L) (p : Centre L x b c)
    (n : rich L x = 5) (rb : Regular L x b) (rc : Regular L x c)
    (qb : Quiet L x b) (qc : Quiet L x c)
    (hi : Gold L i x) (hj : Gold L j x) (hk : Gold L k x)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (u : serves L j (flip b x i)) (v : serves L k (flip b x j))
    (z : serves L i (flip b x k))
    (a : Skip x t i j k) (h : Skip x s i j k) (ne : t ≠ s)
    (mt : t ∈ atPoint L (flip b (flip b (flip b x i) j) k))
    (ms : s ∈ atPoint L (flip c (flip c (flip c x i) j) k))
    (high : 21 < Junction.bill L x) :
    width t s i j k ≤ triples L x := by
  obtain ⟨D,nd,len,m⟩ := hits cov w p n rb rc qb qc hi hj hk ij jk ki u v z a h ne mt ms
  rw [←len]
  exact triple_list high nd fun y my =>
    ⟨(m y my).1,tri p rb rc qb qc hi hj hk ij jk ki u v z (m y my).2⟩

theorem pile {α : Type} {n : Nat} (D : Fin n → List α)
    (nd : ∀ i, (D i).Nodup) (sep : ∀ i j y, y ∈ D i → y ∈ D j → i=j) :
    ∃ out : List α, out.Nodup ∧ out.length = sumI (fun i => (D i).length) ∧
      ∀ y ∈ out, ∃ i, y ∈ D i := by
  induction n with
  | zero => exact ⟨[],List.nodup_nil,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨out,od,len,m⟩ := ih (fun i => D i.succ) (fun i => nd _) (fun i j y a b =>
      Fin.succ_inj.mp (sep _ _ y a b))
    refine ⟨D 0 ++ out,List.nodup_append.mpr ⟨nd 0,od,?_⟩,?_,?_⟩
    · rintro a ma b mb rfl
      obtain ⟨i,mi⟩ := m a mb
      exact Fin.succ_ne_zero i (sep _ _ _ mi ma)
    · rw [List.length_append,len];rfl
    intro a ma
    rcases List.mem_append.mp ma with l|r
    · exact ⟨0,l⟩
    obtain ⟨i,mi⟩ := m a r
    exact ⟨i.succ,mi⟩

variable {f : Fin 5 → Fin d}

def Claim (L : List (Box d)) (x : Window d) (b c : Box d) (f : Fin 5 → Fin d) (q : Nat) :=
  q=0 ∨ ∃ t s, t≠s ∧ Skip x t (f 0) (f 1) (f 3) ∧ Skip x s (f 0) (f 1) (f 3) ∧
    t ∈ atPoint L (flip b (flip b (flip b x (f 0)) (f 1)) (f 3)) ∧
    s ∈ atPoint L (flip c (flip c (flip c x (f 0)) (f 1)) (f 3)) ∧
    q ≤ width t s (f 0) (f 1) (f 3)

theorem extract (h : Peak L x b c) (w : Wheel L x b f)
    {q : Nat} (pay : Claim L x b c f q) :
    ∃ D : List (Window d), D.Nodup ∧ q ≤ D.length ∧
      ∀ y ∈ D, 4 ≤ count L y ∧ Tri L x y ∧ Fan x y (f 0) (f 1) (f 3) := by
  rcases pay with rfl|⟨t,s,ne,a,g,mt,ms,cost⟩
  · exact ⟨[],List.nodup_nil,Nat.zero_le _,by simp⟩
  have l := w.sep (by decide : (0:Fin 5) ≠ 1)
  have m := w.sep (by decide : (1:Fin 5) ≠ 3)
  have n := w.sep (by decide : (3:Fin 5) ≠ 0)
  obtain ⟨D,nd,len,fans⟩ := hits h.cov h.cap h.pair h.five h.rb h.rc h.qb h.qc
    (w.gold 0) (w.gold 1) (w.gold 3) l m n (w.arc 0).1 (w.arc 1).2 (w.arc 3).2 a g ne mt ms
  refine ⟨D,nd,len.symm ▸ cost,fun y my => ⟨(fans y my).1,?_,(fans y my).2⟩⟩
  exact tri h.pair h.rb h.rc h.qb h.qc (w.gold 0) (w.gold 1) (w.gold 3) l m n
    (w.arc 0).1 (w.arc 1).2 (w.arc 3).2 (fans y my).2

def Exact (x y : Window d) (f : Fin 5 → Fin d) :=
  ∀ u, axis y u ≠ axis x u ↔ u=f 0 ∨ u=f 1 ∨ u=f 3

private theorem fixed (a : Fan x y (f 0) (f 1) (f 3)) : Exact x y f := by
  intro u
  exact ⟨fun h => Classical.byContradiction fun n => h ((a u).2 n),
    fun h => ((a u).1 h).2.2.symm⟩

private theorem cyclic : ∀ r s : Fin 5,
    (∀ u, (u=r+0 ∨ u=r+1 ∨ u=r+3) ↔ (u=s+0 ∨ u=s+1 ∨ u=s+3)) → r=s := by
  decide +kernel

theorem sep5 (w : Wheel L x b f) {r s : Fin 5}
    (a : Exact x y (rot f r)) (m : Exact x y (rot f s)) : r=s := by
  apply cyclic;intro u
  have iff (i j) : f i = f j ↔ i=j := ⟨w.inj i j,congrArg f⟩
  simpa only [rot,iff] using (a (f u)).symm.trans (m (f u))

theorem sumPaid (h : Peak L x b c) (w : Wheel L x b f)
    {P : Fin 5 → Nat} (pay : ∀ r, Claim L x b c (rot f r) (P r)) :
    sumI P ≤ triples L x := by
  let D (r) := (extract h (w.spin r) (pay r)).choose
  have m (r) := (extract h (w.spin r) (pay r)).choose_spec
  have uniq (i j) (y) (a : y ∈ D i) (b : y ∈ D j) : i=j :=
    sep5 w (fixed ((m i).2.2 y a).2.2) (fixed ((m j).2.2 y b).2.2)
  obtain ⟨out,nd,len,idx⟩ := pile D (fun i => (m i).1) uniq
  have high : 21 < Junction.bill L x := by
    rw [(extreme h.cov h.cap h.pair h.high h.rb h.rc h.qb h.qc).2.1];decide
  have cmp := sumI_mono (f:=P) (g:=fun i => (D i).length) (fun i => (m i).2.1)
  rw [←len] at cmp
  refine Nat.le_trans cmp (triple_list high nd ?_)
  intro y my
  obtain ⟨i,mi⟩ := idx y my
  have info := (m i).2.2 y mi
  exact ⟨info.1,info.2.1⟩

end Rim

end Ternary.Active.Refine.Foot.Offset.Front.HubBox
