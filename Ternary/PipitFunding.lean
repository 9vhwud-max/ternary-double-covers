import Ternary.PipitSlice

/-! Charge each even star set by the entire volume of the masks singleton on it. -/
namespace Ternary.Pipit
open Lower Chart FiberPair Junco Tilia Oriole
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J K E H : Ax} {L A B : Fam} {M N : Cargo} {i : Nat} {x y t : W} {b : Crate}

def prize (I : Ax) (M : Cargo) (E : Ax) :=
  total M (fun b => bulk I b * (bulk E b % 2))

theorem prize_perm (p : I.Perm J) (M : Cargo) (E : Ax) :
    prize I M E = prize J M E :=
  total_eq fun _ _ => by rw [bulk_perm p]

theorem distribute (d : K.Nodup) (r : I.Perm (J++K)) (M : Cargo) (E : Ax) :
    FiberPair.weight K (fun t => prize J (select K t M) E) = prize I M E := by
  unfold prize
  rw [integrate d]
  exact total_eq fun b _ => by rw [bulk_perm r,bulk_append];grind

theorem odd_bump (I : Ax) (M : Cargo) :
    prize I M I % 2 = total M (bulk I) % 2 := by
  induction M with
  | nil => rfl
  | cons b M ih =>
    unfold prize at *
    rw [total_cons,total_cons]
    rcases (show bulk I b % 2 = 0 ∨ bulk I b % 2 = 1 by omega) with a|a <;> rw [a] <;>
      simp only [Nat.mul_zero,Nat.mul_one] <;> omega

theorem oddThree (d : Nat) : 3^d%2 = 1 := by
  induction d with
  | zero => rfl
  | succ n ih => rw [Nat.pow_succ];omega

theorem enough (h : Fits I L M) (d : I.Nodup) (n : 2 ≤ I.length) :
    1 ≤ prize I M I := by
  have a := h.volume d
  have b := odd_bump I M
  have c := oddThree I.length
  have e : 2^I.length * L.length = 4 * (2^(I.length-2)*L.length) := by
    rw [show 4 = 2^2 by decide,←Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le n]
  omega

theorem funding (h : Fits I L M) (d : I.Nodup) (s : E.Sublist I)
    (n : 2 ≤ E.length) : 3^(I.length-E.length) ≤ prize I M E := by
  obtain ⟨K,r⟩ := s.exists_perm_append
  have w := List.nodup_append.mp (r.nodup_iff.mp d)
  have a : FiberPair.weight K (fun _ => 1) ≤
      FiberPair.weight K (fun t => prize E (select K t M) E) :=
    weight_le K fun t => enough (h.restrict d r t) w.1 n
  rw [distribute w.2.1 r] at a
  have b := r.length_eq;rw [List.length_append] at b
  rw [show I.length-E.length=K.length by omega]
  exact Nat.le_trans (by simp [FiberPair.weight,Oriole.constant]) a

end Ternary.Pipit
