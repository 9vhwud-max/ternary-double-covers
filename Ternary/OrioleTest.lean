import Ternary.OrioleTwist

/-! A test point on each subset forces a unique leading coordinate. -/
namespace Ternary.Oriole
open Lower Chart FiberPair Junco Tilia
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J K : Ax} {L M : Fam} {i j k a : Nat} {x y z : W}

variable {s t : Nat → W} {u v : W}

def Lead (J : Ax) (s : Nat → W) (u : W) (i : Nat) :=
  i ∈ J ∧ ∀ j ∈ J, j ≠ i → s i j = u j

def test (a : Nat) (J : Ax) (z u v : W) : W :=
  fun i => if i=a then u i else if i ∈ J then v i else z i

def pairMass (I : Ax) (s t : Nat → W) (x : W) (i : Nat) :=
  hitOn I (s i) x + hitOn I (t i) x

theorem sum_rows (I K : Ax) (s t : Nat → W) (x : W) :
    freq I (K.flatMap (fun i => [s i,t i])) x = total K (pairMass I s t x) := by
  induction K with
  | nil => rfl
  | cons i K ih =>
    unfold freq at *
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,total_cons,ih,pairMass]
    omega

theorem Frame.frequency (p : Frame I L a z u v s t) (m : L.length = 2*I.length)
    (d : I.Nodup) (x : W) :
    freq I L x = total I (pairMass I s t x) := by
  rw [←sum_rows]
  exact total_perm (p.all d m) _

theorem Frame.head (p : Frame I L a z u v s t) (r : J ⊆ I) (ne : a ∉ J)
    (f : 0 < J.length) : pairMass I s t (test a J z u v) a = 1 := by
  obtain ⟨k,hk⟩ := List.exists_mem_of_length_pos f
  have ks : k ≠ a := by intro e;subst k;contradiction
  have hit : hitOn I (s a) (test a J z u v) = 1 := by
    apply (avoids _ _ _).2
    intro i hi
    by_cases ia : i = a
    · subst i;simp [test,(p.first p.root).2,Ne.symm (p.tri a p.root).1]
    obtain ⟨w,_,y⟩ := p.tri i hi
    by_cases e : i ∈ J <;> simp [test,ia,e,(p.left i hi ia).1,w,y]
  have miss : hitOn I (t a) (test a J z u v) = 0 := by
    refine (hit_bit _ _ _).resolve_right ?_
    intro e
    apply (avoids _ _ _).1 e k (r hk)
    simp [test,ks,hk,(p.left k (r hk) ks).2]
  simp [pairMass,hit,miss]

theorem Frame.next (p : Frame I L a z u v s t) (r : J ⊆ I) (ne : a ∉ J)
    (hi : i ∈ I) (ia : i ≠ a) :
    pairMass I s t (test a J z u v) i = 1 ↔ Lead J s u i := by
  have zt : hitOn I (t i) (test a J z u v) = 0 := by
    refine (hit_bit _ _ _).resolve_right ?_
    intro e
    apply (avoids _ _ _).1 e a p.root
    simp [test,(p.right i hi ia).2]
  rw [pairMass,zt,Nat.add_zero,avoids]
  constructor
  · intro h
    have mem : i ∈ J := by
      by_cases ik : i ∈ J
      · exact ik
      · exact False.elim (h i hi (by simp [test,ia,ik,(p.first hi).2]))
    refine ⟨mem,?_⟩
    intro j hj ji
    by_cases ja : j=a
    · subst j
      exact False.elim (ne hj)
    exact ((p.offdiag hi (r hj) ji).resolve_right (fun e =>
      h j (r hj) (by simp [test,ja,hj,e.1]))).1
  · rintro ⟨mem,h⟩ j hj
    by_cases ja : j=a
    · subst j
      simp [test,(p.right i hi ia).1,Ne.symm (p.tri a p.root).2.2]
    by_cases ji : j=i
    · subst j;simp [test,ia,mem,(p.first hi).2,Ne.symm (p.tri i hi).2.1]
    by_cases q : j ∈ J
    · simp [test,ja,q,h j q ji,(p.tri j hj).2.2]
    · simp [test,ja,q,(p.off hi hj ji).1]

end Ternary.Oriole
