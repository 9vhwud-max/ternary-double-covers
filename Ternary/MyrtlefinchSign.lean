import Ternary.MyrtlefinchWidth

/-! Compute the sign from exactly the true free positions. -/
namespace Ternary.Myrtlefinch
open Lower Chart
set_option maxHeartbeats 5020000
set_option maxRecDepth 5026

open Joint Gannet Nightjar
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i j k l : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}
open Blossomhead
variable {D E : Fan d}
open Eagleowl
open Sapphirefly
open Leaftosser

theorem normalized (r : Point d) (m : Word Bool d) (b : Box d) :
    0 ≤ (-1 : Int)^litD (Free r b) m * raw r b m := by
  induction d with
  | zero => change 0 ≤ (-1:Int)^0 * 1; decide
  | succ d ih =>
    have hp := ih r.2 m.2 b.2
    rw [lit_cons,raw_cons]
    have he : Free r b 0 ↔ b.1 = .one r.1 := Iff.rfl
    simp only [he]
    change 0 ≤ (-1 : Int)^((if b.1 = .one r.1 ∧ m.1 = true then 1 else 0) +
       litD (Free r.2 b.2) m.2) * (cell r.1 b.1 m.1 * raw r.2 b.2 m.2)
    by_cases e : b.1 = .one r.1
    · have hc := structure_cell r.1 b.1
      rw [ite_eq_left e] at hc
      cases hm : m.1
      · simpa [hc.1] using hp
      rw [hc.2]
      simpa [e,Int.pow_add,Int.neg_mul_neg] using hp
    have hx := Int.mul_nonneg (signs _ _ e m.1).1 hp
    simp only [e,false_and,ite_false,Nat.zero_add]
    rw [Int.mul_left_comm]
    exact hx

theorem neg_not_two (hn : bid r m a < 0) : litD (Free r a.1) m ≠ 2 := by
  intro ht
  have hp := normalized r m a.1
  rw [ht,show (-1:Int)^2 = 1 by decide,Int.one_mul] at hp
  have hh : 0 ≤ bid r m a := Int.mul_nonneg (Int.le_of_lt (price_ge _)) hp
  omega

theorem sender_size (hf : send L r m D ≠ 0) :
    2 ≤ spanD D ∧ litD D m ≠ 2 := by
  obtain ⟨a,_,hn,rfl,hk⟩ := real_negative hf
  rw [width_free]
  exact ⟨hk,neg_not_two hn⟩

end Ternary.Myrtlefinch
