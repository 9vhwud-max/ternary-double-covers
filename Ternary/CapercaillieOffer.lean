import Ternary.CapercaillieDefect

/-! Three offers in the same column. -/
namespace Ternary.Capercaillie
open Lower Chart
set_option maxHeartbeats 5920000
set_option maxRecDepth 5926

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v z : Window d}
open scoped Classical
open Whiteneck
open Violetcap
open Specklewing
open Moorhen Olivewing Bluehood Redcrest Ridgetop Tigerfinch Topaza Grayhood
variable {m : Fin d} {q r : Nat} {a : Ink}

noncomputable def kept (L : List (Box d)) (q r : Nat) (a : Ink) (z : Window d)
    (i : Fin d) : Triple d := fun k l m =>
  linePrice L r k z * linePrice L r l z * linePrice L r m z *
    test (Triangle L q a z k l m i)

/-- Pay for just one failed comparison. The third row keeps its actual weight. -/
theorem three_offers (h : Double L) (q r : Nat) (a : Ink) (z : Window d) (i k l m : Fin d) :
    offer L q r a z i k * offer L q r a z i l * offer L q r a z i m ≤
      kept L q r a z i k l m +
      defect L q r z i k l * offer L q r a z i m +
      defect L q r z i k m * offer L q r a z i l +
      offer L q r a z i k * defect L q r z i l m := by
  by_cases p : 0 < offer L q r a z i k
  case neg => simp [Nat.eq_zero_of_not_pos p]
  by_cases s : 0 < offer L q r a z i l
  case neg => simp [Nat.eq_zero_of_not_pos s]
  by_cases t : 0 < offer L q r a z i m
  case neg => simp [Nat.eq_zero_of_not_pos t]
  by_cases kl : ClearPair L q z i k l
  case neg =>
    have := Nat.mul_le_mul_right (offer L q r a z i m) (unclear h kl r a)
    omega
  by_cases km : ClearPair L q z i k m
  case neg =>
    rw [Nat.mul_right_comm]
    have := Nat.mul_le_mul_right (offer L q r a z i l) (unclear h km r a)
    omega
  by_cases lm : ClearPair L q z i l m
  case neg =>
    rw [Nat.mul_assoc]
    have := Nat.mul_le_mul_left (offer L q r a z i k) (unclear h lm r a)
    omega
  have b : Triangle L q a z k l m i := ⟨lit p,lit s,lit t,kl,km,lm⟩
  rw [kept,yes b,Nat.mul_one]
  have := Nat.mul_le_mul (Nat.mul_le_mul (offer_le L q r a z i k)
    (offer_le L q r a z i l)) (offer_le L q r a z i m)
  omega

end Ternary.Capercaillie
