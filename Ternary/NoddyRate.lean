import Ternary.NoddyCounts

/-! Combine actual fees and the fall of the common potential. -/
namespace Ternary.Noddy
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay Kea Lyrebird Motmot Mynah
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


noncomputable def raw (A : List (Box d)) (i j : Fin d) :=
  if Sends A i j then fee A i j else 0

noncomputable def rateNet (A : List (Box d)) (i j : Fin d) :=
  net (singlesAt A j) (raw A i j)

def Safe (A : List (Box d)) := ∀ j, singlesAt A j≤6
def fund (A : List (Box d)) := sumI (fun j => stake (singlesAt A j))

theorem safe_letter (a : Safe L) (i) (v : Fin 3) : Safe (restrictList L i v) := by
  intro j;have := letter_cap L i v j;have := a (old i j);omega

theorem price_cut (a : Safe L) (i) (j : Fin d) :
    sum3 (fun v => stake (singlesAt (restrictList L i v) j)) + 8*raw L i (old i j) ≤
      2*stake (singlesAt L (old i j)) + rateNet L i (old i j) := by
  have g : raw L i (old i j) ≤ fee L i (old i j) := by unfold raw;split <;> omega
  have k (v) : singlesAt (restrictList L i v) j + raw L i (old i j) ≤
      singlesAt L (old i j) := Nat.le_trans (Nat.add_le_add_left g _) (row_at L i v j)
  exact numbers (a _) (Nat.le_trans (Nat.mul_le_mul_left _ g) (fee_bound L _ _))
    (k _) (k _) (k _) (letter_sum L i j)

theorem price_unit (A : List (Box d)) (j k : Fin d) : rateNet A j k≤8 := by
  unfold rateNet net;repeat' first | omega | split

theorem no_edge (h : ¬Sends A j k) : raw A j k=0 ∧ rateNet A j k=0 := by
  simp [rateNet,net,raw,h]

end Ternary.Noddy
