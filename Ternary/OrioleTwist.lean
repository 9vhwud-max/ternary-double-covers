import Ternary.OrioleRows

/-! Normalize the row pair at a pivot and orient every other row against it. -/
namespace Ternary.Oriole
open Lower Chart FiberPair Junco Tilia
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J K : Ax} {L M : Fam} {i j k a : Nat} {x y z : W}

structure Frame (I : Ax) (L : Fam) (a : Nat) (z u v : W) (s t : Nat → W) : Prop
    extends Pack I L z s t where
  root : a ∈ I
  tri : ∀ i ∈ I, u i ≠ z i ∧ v i ≠ z i ∧ u i ≠ v i
  left : ∀ i ∈ I, i ≠ a → s a i = u i ∧ t a i = v i
  right : ∀ i ∈ I, i ≠ a → s i a = v a ∧ t i a = u a

variable {s t : Nat → W} {u v : W}

theorem opposite {b c f g h : Z} (x : b ≠ h ∧ c ≠ h ∧ b ≠ c)
    (y : f ≠ h ∧ g ≠ h ∧ f ≠ g) : (b=f ∧ c=g) ∨ (b=g ∧ c=f) := by
  revert b c f g h;decide +kernel

theorem orient (p : Pack I L z s t) (ha : a ∈ I) :
    ∃ u v s' t', Frame I L a z u v s' t' := by
  obtain ⟨b,c,e,f,g⟩ := twoOthers (z a)
  let u := put (s a) a b
  let v := put (t a) a c
  have e1 : u a = b := ite_eq_left rfl
  have e2 : v a = c := ite_eq_left rfl
  have cols (i) (hi : i ∈ I) : u i ≠ z i ∧ v i ≠ z i ∧ u i ≠ v i := by
    by_cases h : i = a
    · subst i;rw [e1,e2];exact ⟨e,f,g⟩
    · simp only [u,v,FiberPair.put,ite_eq_right (Ne.symm h)];exact p.off ha hi h
  let q i := i ≠ a ∧ s i a ≠ v a
  let S i := if q i then t i else s i
  let T i := if q i then s i else t i
  refine ⟨u,v,S,T,⟨?_,?_,p.sep⟩,ha,cols,?_,?_⟩
  · intro i hi
    by_cases h : q i
    · simpa [S,T,h] using (p.partRows i hi).trans (List.Perm.swap _ _ [])
    · simpa [S,T,h] using p.partRows i hi
  · intro i hi j hj ne
    by_cases h : q i
    · simpa [S,T,h] using (p.diff i hi j hj ne).symm
    · simpa [S,T,h] using p.diff i hi j hj ne
  · intro i _ ne;simp [S,T,q,u,v,FiberPair.put,Ne.symm ne]
  · intro i hi ne
    have y := (cols a ha).2.2
    rcases opposite (p.off hi ha ne.symm) (cols a ha) with ⟨l,r⟩|⟨l,r⟩ <;>
      simp [S,T,q,l,r,y,ne]

theorem Frame.offdiag (p : Frame I L a z u v s t) (hi : i ∈ I)
    (hj : j ∈ I) (ne : j ≠ i) :
    (s i j = u j ∧ t i j = v j) ∨ (s i j = v j ∧ t i j = u j) :=
  opposite (p.off hi hj ne) (p.tri j hj)

end Ternary.Oriole
