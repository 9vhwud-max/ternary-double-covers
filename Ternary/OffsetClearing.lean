import Ternary.OffsetCut
import Ternary.PressureFive

/-! Use only triples billing the union of adjusted-deficit islands.
Windows outside this union pay their reserve and keep an explicit
surplus. A triple shared by several islands is still capped once. -/
namespace Ternary.Active.Refine.Foot.Offset
open Chart Lower Cascade
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}

noncomputable def surplus (L : List (Box d)) :=
  120*subtotal (outside (needy L)) (count L) - due L (outside (needy L))

theorem clearing (h : Double L) (w : Five L) (C : List (List (Box d)))
    (q : List (Box d) → Nat) (full : CoversCut L (needy L) C q) :
    1080*4^d + 8*census 1 1 (single L) + 9*(2^d * total L thinFee) + 9*surplus L ≤
      1080*(2^d*L.length) + 18*total C (fun T => q T * credit 5 T) := by
  have b := local_clearing h w C q (needy_bin L) (needy_closed L) full
  have s := partition (needy_bin L) (single L)
  have a := partition (needy_bin L) (fun _ => 1)
  simp only [subtotal,Nat.mul_one,census_const] at a
  rw [Nat.one_mul] at a
  change census 1 1 (needy L) + census 1 1 (outside (needy L)) = 4^d at a
  have n := partition (needy_bin L) (count L)
  rw [census_count] at n
  have t := partition (needy_bin L) (thinMass L)
  rw [thin_total] at t
  have v := needy_rest h
  unfold surplus due at *
  omega

theorem clearing_price (h : Double L) (w : Five L) (C : List (List (Box d)))
    (q : List (Box d) → Nat) (full : CoversCut L (needy L) C q)
    (r : Nat) (bonus : 2^d * r ≤ 16*surplus L) :
    1920*2^d + 16*total L thinFee + r < total C q + 1920*L.length := by
  have b (T : List (Box d)) : 32*(q T * credit 5 T) ≤ 2^d*q T := by
    rw [Nat.mul_left_comm,Nat.mul_comm (2^d)]
    exact Nat.mul_le_mul_left _ (credit_bound 5 T)
  have u := total_le C _ _ (fun T _ => b T)
  rw [total_scale,total_scale] at u
  have := clearing h w C q full
  have := compulsory h
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm _ 1920,←Nat.mul_pow,show 2*2=4 by decide,
    Nat.mul_add,Nat.mul_left_comm _ 1920,Nat.mul_left_comm _ 16]
  omega

theorem clearing_scarcity (h : Double L) (w : Five L) (C : List (List (Box d)))
    (full : ∀ i x, needy L x = 1 → pure L i x → 0 < actual L i x → carriers L i x ∈ C)
    (r : Nat) (bonus : 2^d * (10*r) ≤ 16*surplus L) :
    192*2^d + 13 + r ≤ C.length + 192*L.length := by
  have b := clearing_price h w C (fun _ => 10)
    (fun i x k p a => ⟨full i x k p a, Nat.min_le_left _ _⟩) _ bonus
  have := fee_min h
  rw [total_const] at b; omega

theorem clearing_few (h : Double L) (w : Five L) (C : List (List (Box d)))
    (full : ∀ i x, needy L x = 1 → pure L i x → 0 < actual L i x → carriers L i x ∈ C)
    (size : C.length ≤ 204) : 2^d ≤ L.length := by
  have := clearing_scarcity h w C full 0 (by simp)
  omega

/-! A uniform bound that does not ask for a catalogue as input. -/
theorem pure_budget (L : List (Box d)) : pureCost L ≤ 10 * holes L := by
  classical
  unfold pureCost holes
  rw [←census_mul]
  apply census_mono
  intro x
  have a (i : Fin d) : pureBill L i x ≤ 10 * flag L i x := by
    by_cases u : pure L i x
    · simp [pureBill,u,flag,u.1,actual]; omega
    simp [pureBill,u]
  have t := sumI_mono a
  rw [sumI_mul] at t
  exact Nat.le_trans t (Nat.mul_le_mul_left _ (flag_sum L x))

noncomputable def unused (L : List (Box d)) := 10 * holes L - pureCost L

theorem strengthened (h : Double L) (w : Five L) :
    10800*4^d + 88*census 1 1 (single L) + 99*(2^d*total L thinFee) +
      198*unused L + 720*census 1 1 (multiple L) ≤ 11880*(2^d*L.length) := by
  have := all_marks h w
  have := pure_budget L
  have := five_balance h w
  have := (Dispatch.mass h).1
  unfold unused
  omega

theorem five_floor (h : Double L) (w : Five L) :
    1200 * 2^d + 11*total L thinFee < 1320 * L.length := by
  have := strengthened h w
  have := compulsory h
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [Nat.mul_add,Nat.mul_left_comm _ 1200,←Nat.mul_pow,show 2*2=4 by decide,
    Nat.mul_left_comm _ 1320,Nat.mul_left_comm _ 11]
  omega

end Ternary.Active.Refine.Foot.Offset
