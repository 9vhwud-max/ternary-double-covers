import Ternary.BeaconPooled
import Ternary.BeaconPrice
import Ternary.BeaconRate

namespace Ternary.Beacon
open Active Active.Refine Stream Lower Chart SupportCode
open Active.Refine.Foot Active.Refine.Foot.Offset.Carrier
open scoped Classical
set_option maxHeartbeats 2200000
variable {d : Nat} {L : List (Box d)} {i : Fin d} {r : Nat} {x : Window d}

open Active.Refine.Foot.Offset.Front.Purse
variable {F : Box d → Nat}

/-- Rank-local excess is a vertex fee; an occurrence is paid at most
once even if many different ranks attain its maximum. -/
theorem vertices (p : ∀ b ∈ L, ∀ r, Stream.load L r b ≤ 3+F b) :
    Fees L F (fun _ _ => 0) := by
  intro x b m c n r
  have k : sumI (Stream.ends L r b c) ≤ Stream.load L r b + Stream.load L r c := by
    unfold Stream.load;rw [←sumI_add];apply sumI_mono
    intro i;by_cases t : rank L i = r
    · simp [Stream.ends,t];split <;> omega
    simp [Stream.ends,t]
  have := p b (marked.mp m).1 r
  have := p c (marked.mp n).1 r
  omega

theorem zeroEdges (L : List (Box d)) (F : Box d → Nat) :
    expense L F (fun _ _ => 0) = 2^d*total L F := by
  have k (A : List (Box d)) : duos A (fun _ _ => 0) = 0 := by
    induction A with
    | nil => rfl
    | cons t A ih => simp [duos,ih,total_const]
  simp [expense,k]

theorem allRanks (h : Double L) (p : ∀ b ∈ L, ∀ r, Stream.load L r b ≤ 3+F b) :
    6*4^d + 6*census 1 1 (Stream.heavy L) +
      3*census 1 1 (fun x => count L x - 4) + 6*census 1 1 (Stream.idle L) ≤
      6*(2^d*L.length) + 2^d*total L F := by
  rw [←zeroEdges];exact unrestricted h (vertices p)

theorem twoFifths (h : Double L) (w : Five L)
    (p : ∀ b ∈ L, ∀ r, Stream.load L r b ≤ 3+F b)
    {g : Fin d → Window d → Nat} (ok : ∀ i x, g i x ≤ Prism.source L i x)
    (net : 4^d + 20*Prism.chosen g ≤ 20*census 1 1 (Prism.seen g))
    (thin : 5*total L F ≤ 2*L.length) : 2^d ≤ L.length := by
  apply Nat.le_of_not_gt;intro bad
  have b := Nat.mul_le_mul_left (2^d) (Nat.le_trans thin (Nat.mul_le_mul_left 2 (Nat.le_of_lt bad)))
  rw [Nat.mul_left_comm _ 5,Nat.mul_left_comm _ 2,←Nat.mul_pow,show 2*2=4 by rfl] at b
  have a := intermediate h w (vertices p) ok net (by rw [zeroEdges];exact b)
  omega

end Ternary.Beacon
