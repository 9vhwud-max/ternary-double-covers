import Ternary.OwletBill

/-! A sharp ordinary occurrence has precisely one side missing the root. -/
namespace Ternary.Owlet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint Gannet Nightjar
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}

theorem sharp_pos (k : 2 ≤ d) (h : Punctured L r) (e : L.length = 2^d)
    (z : a ∈ L) (v : 0 < bid r m a) : bid r m a = 2 := by
  have t : penny r m a ≤ thin L r :=
    Nat.le_trans (member_le z _) (entry (smallAt L r) m)
  have u := at_most_two k h m z
  rw [(tight_free k h e).1,penny] at t
  split at t <;> omega

theorem sharp_axis (k : 2 ≤ d) (h : Punctured L r) (e : L.length = 2^d)
    (z : a ∈ L) (p : a.2 = false) (v : 0 < bid r m a) :
    ∃ i, Bridge r a i ∧ axis m i = true ∧ pop m = 1 ∧
      ∀ j, j ≠ i → axis m j = false ∧ isPair (axis a.1 j) = 1 := by
  obtain ⟨i,b⟩ := bridge_pick (sharp_pos k h e z v) p
  have t : Leaf L r m i := ⟨a,z,v,b⟩
  have c : Center L r (other m i) := ⟨i,by rw [(toggle m i).2.1];exact t⟩
  have w := (tight_shape k h e c).1
  refine ⟨i,b,t.up,by rw [pop_off m t.up,w],?_⟩
  intro j u
  have g : axis m j = false := by
    cases y : axis m j with
    | false => rfl
    | true =>
      have x : axis (other m i) j = true := by rw [away_bit m u.symm,y]
      have := pop_off _ x;omega
  refine ⟨g,?_⟩
  have f : axis a.1 j ≠ .one (axis r j) := clean_iff.mp (h.clean a z) j
  have l : cell (axis r j) (axis a.1 j) false ≠ 0 := by
    intro q
    rw [bid_here r m j,g,q,Int.mul_zero] at v
    omega
  have q (u : Fin 3) (s : Side) :
      s ≠ .one u → cell u s false ≠ 0 → isPair s = 1 := by
    cases s <;> rename_i x <;> revert x u <;> decide
  exact q _ _ f l

theorem tight_ordinary (k : 2 ≤ d) (h : Punctured L r) (e : L.length = 2^d)
    (z : a ∈ L) (p : a.2 = false) :
    ∃ i, Bridge r a i ∧ ∀ j, j ≠ i → isPair (axis a.1 j) = 1 ∧
      (axis a.1 j).hit (axis r j) = 1 := by
  have v : 0 < bid r (base r a.1) a := Int.mul_pos (price_ge _) (base_bid r a.1)
  obtain ⟨i,b,_,_,y⟩ := sharp_axis k h e z p v
  refine ⟨i,b,fun j u => ⟨(y j u).2,?_⟩⟩
  have f : axis a.1 j ≠ .one (axis r j) := clean_iff.mp (h.clean a z) j
  have l : cell (axis r j) (axis a.1 j) false ≠ 0 := by
    intro q
    rw [bid_here r (base r a.1) j,(y j u).1,q,Int.mul_zero] at v
    omega
  have q (u : Fin 3) (s : Side) :
      s ≠ .one u → cell u s false ≠ 0 → s.hit u = 1 := by
    cases s <;> rename_i x <;> revert x u <;> decide
  exact q _ _ f l

end Ternary.Owlet
