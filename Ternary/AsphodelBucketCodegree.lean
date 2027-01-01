import Ternary.AsphodelBucketTwo

/-! The two-column bound for the entire arrival matrix. -/
namespace Ternary.AsphodelBucket
open Cycle Lift
set_option maxHeartbeats 16770000
set_option maxRecDepth 16776

open Lower Chart Plover Heron Pine Auk Brant
open AsphodelPulse AsphodelTrit AsphodelLetter AsphodelRemainderPair
open AsphodelChoice AsphodelPathsPair
variable {d : Nat} {L : List (Box d)} {z v : Window d} {i j k l : Fin d}
open AsphodelChannels
noncomputable def meetRows (L : List (Box d)) (z : Window d) (i j : Fin d) :=
  sumI (fun k => arrival L i k z * arrival L j k z)

theorem off_diagonal (g : Upright L) (z : Window d) (ij : i≠j) :
    meetRows L z i j≤2 := by
  apply two_places (fun k => Rise L z i k ∧ Rise L z j k)
  · intro k
    exact Nat.mul_le_mul (bit _) (bit _)
  · intro k p
    by_cases t : Rise L z i k
    · have n : ¬Rise L z j k := fun e => p ⟨t,e⟩
      rw [arrival,arrival,no n,Nat.mul_zero]
    rw [arrival,no t,Nat.zero_mul]
  intro k l m kl km lm a b c
  exact no_rectangle g ij kl km lm a.1 a.2 b.1 b.2 c.1 c.2

end Ternary.AsphodelBucket
