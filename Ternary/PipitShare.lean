import Ternary.PipitSections

/-! Independent reserves for the two children. -/
namespace Ternary.Pipit
open Lower Chart FiberPair Junco Tilia Oriole
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J K E H : Ax} {L A B : Fam} {M N : Cargo} {i : Nat} {x y t : W} {b : Crate}

theorem empty_in (I : Ax) : [] ∈ parts I := by
  induction I with
  | nil => simp [parts]
  | cons i I ih => exact List.mem_append.mpr (.inl ih)

theorem account_perm (h : Fits I L M) (d : I.Nodup) (p : 0 < L.length) (r : I.Perm J) :
    bank I M = bank J M := by
  have q := (h.permute r).account (r.nodup_iff.mp d) p
  have z := h.account d p
  rw [r.length_eq] at z;omega

theorem independent (h : Fits I L M) (d : I.Nodup) (p : 0 < L.length)
    (r : I.Perm (J++K)) :
    total (parts J) (delta I M) + total (parts K) (delta I M) ≤ bank I M := by
  have e : bank I M = total (parts (J++K)) (delta I M) := by
    rw [account_perm h d p r]
    exact total_eq fun _ _ => (delta_perm r _ _).symm
  rw [e,parts_append,←parts_empty J (total (parts K) (delta I M)),←total_plus]
  apply total_le
  intro E he
  by_cases a : E=[]
  · subst E;simp [delta_nil h d]
  · have z := term (empty_in K) (fun H => delta I M (E++H))
    simpa [a] using z

theorem subbank (h : Fits I L M) (d : I.Nodup) (r : I.Perm (J++K))
    {q : Nat} (x : W) (v : ∀ t, hitOn K x t = 1 →
      q*2^J.length ≤ 2*bank J (select K t M)) :
    q * 2^I.length ≤ 2 * total (parts J) (delta I M) := by
  have e := weight_le K (f:=fun t => (q*2^J.length) * hitOn K x t)
    (g:=fun t => 2*bank J (select K t M)) (by
      intro t
      rcases hit_bit K x t with a|a
      · simp [a]
      · rw [a,Nat.mul_one];exact v t a)
  have k := (List.nodup_append.mp (r.nodup_iff.mp d)).2.1
  rw [wt_scale,wt_hit _ k,wt_scale,bank_section h d r] at e
  rw [r.length_eq,List.length_append,Nat.pow_add,←Nat.mul_assoc]
  exact e

end Ternary.Pipit
