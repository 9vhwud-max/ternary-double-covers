import Ternary.IbisEven

/-! Disjoint, uncovered, and multiply claimed gaps in the joint ticket bound. -/
namespace Ternary.Ibis
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora Myrtle

variable {d : Nat} {L : List (Box d)} {s i j k : Fin d} {o : Fin d → Z} {f : Fin d → Fin d}

noncomputable def loadAt (L : List (Box d)) (i k : Fin d) :=
  sumI fun j => extra L i j k

noncomputable def toll (L : List (Box d)) (s i k : Fin d) :=
  (gap L s i k - loadAt L i k) + 5*(loadAt L i k - gap L s i k)

noncomputable def degree (L : List (Box d)) (s i : Fin d) := sumI (gap L s i)
noncomputable def totalToll (L : List (Box d)) (s : Fin d) :=
  sumI fun i => sumI (toll L s i)
noncomputable def odds (L : List (Box d)) (s : Fin d) :=
  sumI fun i => degree L s i % 2

theorem load_degree (L : List (Box d)) (i : Fin d) :
    sumI (loadAt L i) = incidences L i :=
  (Sora.transpose (extra L i)).symm

theorem odd_charge (L : List (Box d)) (s i : Fin d) :
    degree L s i % 2 ≤ sumI (toll L s i) := by
  by_cases e : 0 < sumI (toll L s i)
  · omega
  have t : gap L s i = loadAt L i := by
    funext k
    have p := sumI_ge (toll L s i) k
    have z : toll L s i k = 0 := by omega
    unfold toll at z; omega
  rw [degree,t,load_degree,inc_even]; omega

theorem local_bound (H : Hub L s o) (i k : Fin d) :
    5*gap L s i k + toll L s i k + loadAt L i k ≤
      3*(receipts L s o i k + receipts L s o k i) := by
  have p : 2*gap L s i k ≤ receipts L s o i k + receipts L s o k i := by
    unfold gap
    split
    · next h => exact h.funded H
    · omega
  have t := sumI_mono (fun j => ex_paid L s o i j k)
  rw [sumI_mul,sumI_add] at t
  change 2*loadAt L i k ≤ receipts L s o i k + receipts L s o k i at t
  unfold toll
  omega

theorem toll_bound (H : Hub L s o) :
    5*gaps L s + totalToll L s ≤ 6*C L 3 := by
  have t := sumI_mono (fun i => sumI_mono (local_bound H i))
  simp only [sumI_add,sumI_mul,load_degree] at t
  have r : sumI (fun i => sumI (receipts L s o i)) =
      sumT (ticket L s o) := (turnT (ticket L s o)).symm
  rw [← Sora.transpose (receipts L s o),r] at t
  have z := monoT (F:=Six (ticket L s o))
    (G:=fun i j k => size3 L i j k + extra L i j k) (cap_ticket H)
  rw [six_total,addT,size_total] at z
  change 5*gaps L s + totalToll L s + sumT (extra L) ≤ _ at t
  omega

theorem parity_bound (H : Hub L s o) :
    5*gaps L s + odds L s ≤ 6*C L 3 := by
  apply Nat.le_trans _ (toll_bound H)
  exact Nat.add_le_add_left (sumI_mono (odd_charge L s)) _

end Ternary.Ibis
