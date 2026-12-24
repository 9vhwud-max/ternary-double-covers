import Ternary.OrioleTest

/-! Every subset of the other axes has one leader, giving a linear order. -/
namespace Ternary.Oriole
open Lower Chart FiberPair Junco Tilia
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J K : Ax} {L M : Fam} {i j k a : Nat} {x y z : W}

variable {s t : Nat → W} {u v : W}

theorem bit_sum {f : Nat → Nat} (r : total I f = 1) :
    ∃ i ∈ I, f i = 1 ∧ ∀ j ∈ I, f j = 1 → i = j := by
  induction I with
  | nil => contradiction
  | cons a I ih =>
    rw [total_cons] at r
    by_cases z : f a = 1
    · refine ⟨a,List.mem_cons_self,z,?_⟩
      intro j hj h
      rcases List.mem_cons.mp hj with rfl|m
      · rfl
      have b := r;rw [total_perm (bring m),total_cons] at b;omega
    · obtain ⟨i,hi,y,k⟩ := ih (by omega)
      refine ⟨i,List.mem_cons_of_mem _ hi,y,?_⟩
      intro j hj h
      rcases List.mem_cons.mp hj with rfl|m
      · contradiction
      exact k j m h

def UniqueFirst (I : Ax) (s : Nat → W) (u : W) :=
  ∀ J : Ax, J ⊆ I → 0 < J.length → ∃ i, Lead J s u i ∧ ∀ j, Lead J s u j → i = j

theorem Frame.ordering (p : Frame I L a z u v s t) (m : L.length = 2*I.length)
    (d : I.Nodup) (h : Valid I L) : UniqueFirst (I.erase a) s u := by
  intro J sub non
  have r : J ⊆ I := fun _ hj => List.mem_of_mem_erase (sub hj)
  have ne : a ∉ J := fun e => (erase_ne d (sub e)) rfl
  have g := h (test a J z u v)
  rw [p.frequency m d,total_perm (bring p.root),total_cons,p.head r ne non] at g
  obtain ⟨i,hi,w,e⟩ := bit_sum (f:=pairMass I s t (test a J z u v))
    (I:=I.erase a) (by omega)
  refine ⟨i,(p.next r ne (List.mem_of_mem_erase hi) (erase_ne d hi)).1 w,?_⟩
  intro j hj
  have q := sub hj.1
  exact e j q ((p.next r ne (List.mem_of_mem_erase q) (erase_ne d q)).2 hj)

def Ordered (J : Ax) (s : Nat → W) (u v : W) :=
  J.Pairwise (fun i j => s i j = u j ∧ s j i = v i)

theorem Frame.reverse (p : Frame I L a z u v s t)
    (e : UniqueFirst (I.erase a) s u) (hi : i ∈ I.erase a) (hj : j ∈ I.erase a)
    (ji : j ≠ i) (x : s i j = u j) : s j i = v i := by
  have g : [i,j] ⊆ I.erase a := by simp [hi,hj]
  obtain ⟨k,_,f⟩ := e _ g (by simp)
  have b : s j i ≠ u i := by
    intro y
    have one := f i ⟨by simp,by simp [x]⟩
    have two := f j ⟨by simp,by simp [y]⟩
    exact ji (two.symm.trans one)
  exact ((p.offdiag (List.mem_of_mem_erase hj) (List.mem_of_mem_erase hi)
    ji.symm).resolve_left (fun q => b q.1)).1

theorem Frame.sorted (p : Frame I L a z u v s t)
    (e : UniqueFirst (I.erase a) s u) (d : I.Nodup) :
    ∃ K, I.Perm K ∧ Ordered K s u v := by
  have aux : ∀ n, ∀ J : Ax, J ⊆ I.erase a → J.Nodup → J.length = n →
      ∃ K, J.Perm K ∧ Ordered K s u v := by
    intro n
    induction n with
    | zero =>
      intro J _ _ l
      rw [List.length_eq_zero_iff.mp l]
      exact ⟨[],.refl _,.nil⟩
    | succ n ih =>
      intro J h nd l
      obtain ⟨i,⟨hi,g⟩,_⟩ := e J h (by omega)
      have r : J.erase i ⊆ I.erase a := fun _ hj => h (List.mem_of_mem_erase hj)
      obtain ⟨K,b,y⟩ := ih _ r (nd.erase i) (by rw [List.length_erase_of_mem hi,l];rfl)
      refine ⟨i::K,(bring hi).trans (.cons _ b),List.pairwise_cons.mpr ⟨?_,y⟩⟩
      intro j hj
      have m := b.mem_iff.mpr hj
      have z := g _ (List.mem_of_mem_erase m) (erase_ne nd m)
      exact ⟨z,p.reverse e (h hi) (r m) (erase_ne nd m) z⟩
  obtain ⟨K,w,y⟩ := aux _ (I.erase a) (fun _ h => h) (d.erase _) rfl
  refine ⟨a::K,(bring p.root).trans (.cons _ w),List.pairwise_cons.mpr ⟨?_,y⟩⟩
  intro j hj
  have m := w.mem_iff.mpr hj
  have r := List.mem_of_mem_erase m
  exact ⟨(p.left _ r (erase_ne d m)).1,(p.right _ r (erase_ne d m)).1⟩

end Ternary.Oriole
