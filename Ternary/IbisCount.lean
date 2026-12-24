import Ternary.IbisRound

/-! Summing the three endpoint parities on the same ballots. -/
namespace Ternary.Ibis
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora Myrtle

variable {d : Nat} {L : List (Box d)} {s i j k : Fin d} {o : Fin d → Z} {f : Fin d → Fin d}

def oddBit (V : Array3 d) (i j k : Fin d) := (V i j k + V i k j)%2
def subtotal (V : Array3 d) (i j k : Fin d) := 5*V i j k + oddBit V i j k

theorem count_bill (V : Array3 d) (r : ∀ i j k, V i j k = V k j i) :
    sumT (bill V) = 3*sumT (subtotal V) := by
  have e : bill V = fun i j k =>
      subtotal V i j k + subtotal V j k i + subtotal V k i j := by
    funext i j k
    unfold bill charge subtotal oddBit
    rw [r j k i,r k j i,r k i j]
    omega
  have a := swapT (subtotal V)
  have b := turnT (fun i j k => subtotal V j i k)
  have c := turnT (subtotal V)
  have h := swapT (fun i j k => subtotal V i k j)
  rw [e,addT,addT,← h,← c,← b,← a]; omega

theorem local_row (M : Matching L s f) (H : Hub L s o) (a : Bool) (i : Fin d) :
    5*degree L s i + 2*(degree L s i%2) ≤ plane (subtotal (vote L s o f a) i) := by
  let V := vote L s o f a
  have t : degree L s i ≤ plane (V i) := by
    unfold plane
    rw [Sora.transpose]
    apply sumI_mono; intro k
    unfold gap
    split
    · next g => exact missing M H g a
    · omega
  have z (j : Fin d) : V i j j = 0 := by
    exact diag (by unfold Distinct; simp) L s o f a
  have p := round_plane (V i) z
  change 2*(plane (V i)%2) ≤ plane (oddBit V i) at p
  have q : plane (subtotal V i) = 5*plane (V i) + plane (oddBit V i) := by
    change plane (fun j k => 5*V i j k + oddBit V i j k) = _
    simp only [plane,sumI_add,sumI_mul]
  change _ ≤ plane (subtotal V i)
  omega

theorem one_ballot (M : Matching L s f) (H : Hub L s o) (a : Bool) :
    3*(5*gaps L s + 2*odds L s) ≤ sumT (bill (vote L s o f a)) := by
  rw [count_bill _ (vote_rev M o a)]
  have t := sumI_mono (local_row M H a)
  rw [sumI_add,sumI_mul,sumI_mul] at t
  exact Nat.mul_le_mul_left 3 t

theorem double_vote (M : Matching L s f) (H : Hub L s o) :
    5*gaps L s + 2*odds L s ≤ 6*C L 3 := by
  have p := monoT (F:=both L s o f) (G:=fun i j k => 6*size3 L i j k) (ballot_cap H M)
  unfold both at p
  rw [addT,mulT,size_total] at p
  have := one_ballot M H true
  have := one_ballot M H false
  omega

theorem paired (h : Double L) (a : C L 0 = 0) (b : C L 1 = 3)
    (c : C L 2 = 2*(d-1)) :
    5*(d-1)^2 + 2*(d-1) ≤ 6*C L 3 := by
  obtain ⟨s,u,t,f,M⟩ := matching h a b c
  obtain ⟨o,H⟩ := getHub h a b u t
  have r := double_vote M H
  rwa [match_count M,odd_match M (star_odd h a b c)] at r

end Ternary.Ibis
