import Ternary.HarlequinBit

/-! Synchronizing the first colours one bit at a time. -/
namespace Ternary.Harlequin
open Cycle Lift
set_option maxHeartbeats 6400000
set_option maxRecDepth 6406

variable {i k x y z w : Nat}

/-- The two branches move in opposite positions. Matching the second
    colour forces one more bit of the right first colour, hence of both. -/
theorem cross_bits {l l' r r' g g' j j' : Nat}
    (u : Same k (l+r) (l'+r'))
    (v : Same k (2*(g+j)+r%2^k) (2*(g'+j')+r'%2^k))
    (A : ∀ i, i≤k → Same i l l' → Same i g g')
    (B : ∀ i, i≤k → Same i r r' → Same i j j') :
    Same k l l' ∧ Same k r r' := by
  suffices p : ∀ i, i≤k → Same i l l' ∧ Same i r r' from p k (Nat.le_refl _)
  intro i e
  induction i with
  | zero => exact ⟨zero_place _ _,zero_place _ _⟩
  | succ i ih =>
    have f : i≤k := by omega
    obtain ⟨a,b⟩ := ih f
    have step := paired (plus (A i f a) (B i f b))
    have w := strip_first (narrow v e) step
    have p : Same (i+1) r r' := by
      apply by_residue
      have d : 2^(i+1) ∣ 2^k := by
        obtain ⟨n,q⟩ := Nat.exists_eq_add_of_le e
        exact ⟨2^n,by rw [q,Nat.pow_add]⟩
      rw [←Nat.mod_mod_of_dvd _ d, ←Nat.mod_mod_of_dvd r' d]
      exact residue w
    exact ⟨strip (narrow u e) p,p⟩

end Ternary.Harlequin
