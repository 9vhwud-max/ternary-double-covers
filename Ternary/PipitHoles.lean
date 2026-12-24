import Ternary.PipitAnchor

/-! The complement of an affine leaf has no adjacent points. -/
namespace Ternary.Pipit
open Lower Chart FiberPair Junco Tilia Oriole
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J K E H : Ax} {L A B : Fam} {M N : Cargo} {i : Nat} {x y t : W} {b : Crate}

/-- The nine omitted words are also the nine points missed by the model. -/
theorem missing (r s u v : Z) :
    tally model (r,s,u,v,()) = 0 ↔ u = s+r ∧ v = s + -r := by
  revert r s u v;decide +kernel

theorem distance : ∀ r s p q : Z,
    ((r=p ∧ s=q) ∨ (s+r=q+p ∧ s + -r=q + -p)) →
    r=p ∧ s=q ∧ s+r=q+p ∧ s + -r=q + -p := by decide +kernel

theorem holes {j k l : Nat} {c : Alphabet}
    (g : GoodColours [i,j,k,l] c)
    (p : (L.map (Oriole.write c [i,j,k,l])).Perm model)
    (w : W) (h : freq [i,j,k,l] L w = 0) :
    c k (w k) = c j (w j)+c i (w i) ∧ c l (w l) = c j (w j) + -c i (w i) := by
  rw [←write_freq g] at h
  have e := total_perm p (fun b => hit b (Oriole.read c [i,j,k,l] w))
  change tally _ _ = tally model _ at e
  rw [e] at h
  exact (missing _ _ _ _).mp h

theorem no_adjacent (nd : I.Nodup) (q : IsAffine I L) {a : Nat} (ha : a ∈ I)
    (p : freq I L x = 0) (r : freq I L y = 0)
    (u : ∀ j ∈ I, j ≠ a → x j = y j) : x a = y a := by
  obtain ⟨i,j,k,l,rfl,c,g,h⟩ := q
  obtain ⟨xk,xl⟩ := holes g h x p
  obtain ⟨yk,yl⟩ := holes g h y r
  have w : (c i (x i)=c i (y i) ∧ c j (x j)=c j (y j)) ∨
      (c k (x k)=c k (y k) ∧ c l (x l)=c l (y l)) := by
    by_cases e : i=a ∨ j=a
    · simp at nd
      exact .inr ⟨congrArg _ (u k (by simp) (by grind)),congrArg _ (u l (by simp) (by grind))⟩
    · exact .inl ⟨congrArg _ (u i (by simp) (by grind)),congrArg _ (u j (by simp) (by grind))⟩
  rw [xk,xl,yk,yl] at w
  obtain ⟨v,b,d,e⟩ := distance _ _ _ _ w
  apply (g a ha).1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl
  · exact v
  · exact b
  · exact xk.trans (d.trans yk.symm)
  · exact xl.trans (e.trans yl.symm)

end Ternary.Pipit
