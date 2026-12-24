import Ternary.JuncoRainbow

/-! Maximizing a pivot's degree over all proper one-axis sections. -/
namespace Ternary.Junco
open Lower Chart FiberPair
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J : Ax} {L M : Fam} {i j k l : Nat} {a b c : Z} {x y : W}

theorem maximal (P : Nat → Prop) (n : Nat) (bd : ∀ m, P m → m ≤ n)
    (init : ∃ m, P m) : ∃ m, P m ∧ ∀ z, P z → z ≤ m := by
  induction n with
  | zero =>
    obtain ⟨m,h⟩ := init
    exact ⟨m,h,fun z g => Nat.le_trans (bd z g) (Nat.zero_le _)⟩
  | succ n ih =>
    by_cases w : P (n+1)
    · exact ⟨_,w,bd⟩
    apply ih
    intro m h
    have g := bd m h
    exact Nat.le_of_lt_succ (Nat.lt_of_le_of_ne g (fun e => by subst m;exact w h))

theorem beyond (d : I.Nodup) (J : Ax) (w : J.length < I.length) :
    ∃ k ∈ I, k ∉ J := by
  apply Classical.byContradiction;intro bad
  have p : I ⊆ J := fun k hk => Classical.byContradiction fun e => bad ⟨k,hk,e⟩
  exact Nat.not_lt_of_ge (d.length_le_of_subset p) w

def Fan (I : Ax) (L : Fam) (i j : Nat) (a : Z) (S : Ax) :=
  j ∈ I ∧ j ≠ i ∧ S.Nodup ∧
    ∀ k ∈ S, k ∈ I ∧ k ≠ i ∧ k ≠ j ∧ Edge (cut L j a) i k

theorem largest (d : I.Nodup) (n : 2 ≤ I.length) (L : Fam) (i : Nat) :
    ∃ j a S, Fan I L i j a S ∧
      ∀ k t R, Fan I L i k t R → R.length ≤ S.length := by
  let P (v : Nat) := ∃ j a S, Fan I L i j a S ∧ S.length = v
  have bd (v : Nat) (p : P v) : v ≤ I.length := by
    obtain ⟨_,_,S,⟨_,_,dn,g⟩,rfl⟩ := p
    exact dn.length_le_of_subset (show S ⊆ I from fun k hk => (g k hk).1)
  obtain ⟨j,hj,ji⟩ := beyond d [i] (by simp;omega)
  have init : P 0 := ⟨j,0,[],⟨hj,by simpa using ji,by simp,by simp⟩,rfl⟩
  obtain ⟨_,⟨k,a,S,h,rfl⟩,p⟩ := maximal P _ bd ⟨0,init⟩
  exact ⟨k,a,S,h,fun l t R g => p R.length ⟨l,t,R,g,rfl⟩⟩

theorem toGap (h : Valid I L) (d : I.Nodup) (hi : i ∈ I)
    {S : Ax} (f : Fan I L i j a S)
    (m : ∀ k t R, Fan I L i k t R → R.length ≤ S.length)
    (hk : k ∈ I) (ki : k ≠ i) (kj : k ≠ j)
    (miss : ¬Edge (cut L j a) i k) :
    ∃ p q, Gap L i j k a p q := by
  obtain ⟨p,q,w⟩ := crossed miss
  obtain ⟨hj,ji,dn,g⟩ := f
  refine ⟨p,q,w,?_⟩
  intro t tq v
  have dj : j ∉ S := fun y => (g j y).2.2.1 rfl
  suffices Fan I L i k t (j::S) by have := m k t _ this;simp at this;omega
  refine ⟨hk,ki,List.nodup_cons.mpr ⟨dj,dn⟩,?_⟩
  intro l hl
  rcases List.mem_cons.mp hl with rfl|r
  · exact ⟨hj,ji,kj.symm,v⟩
  obtain ⟨pl,li,lj,sl⟩ := g l r
  have lk : l ≠ k := by intro eq;subst l;exact miss sl
  have u := sl.save (h.slice d hj a) (d.erase _) (erase_in ji.symm hi)
    (erase_in lj pl) li.symm w tq
  rw [cut_comm] at u
  exact ⟨pl,li,lk,u.lift⟩

end Ternary.Junco
