import Ternary.NoddyRate

/-! Include the disappearing source and sum over all surviving coordinates. -/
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


theorem as_list (f : Fin d → Nat) : sumI f = total (List.finRange d) f := by
  induction d with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ,total_cons,move_total,←ih,sumI]

theorem delete_sum (f : Fin (d+1) → Nat) (i : Fin (d+1)) :
    sumI f=f i+sumI (fun j => f (old i j)) := by
  induction d with
  | zero => rw [show i=0 by omega];simp [sumI]
  | succ d ih =>
    cases i using Fin.cases with
    | zero => simp [sumI,old]
    | succ i =>
      have q := ih (fun j => f j.succ) i
      simp only [sumI,old,Fin.cases_zero,Fin.cases_succ] at q ⊢
      omega

theorem change_price (a : Safe L) (i) :
    sum3 (fun v => fund (restrictList L i v)) + 8*sumI (raw L i) +
      2*stake (singlesAt L i) ≤ 2*fund L + sumI (rateNet L i) := by
  have x := sumI_mono (fun j => price_cut a i j)
  simp only [sum3,sumI_add,sumI_mul] at x
  have e : ¬Sends L i i := fun h => h.1 rfl
  unfold fund
  rw [delete_sum (raw L i) i,delete_sum (rateNet L i) i,(no_edge e).1,(no_edge e).2,
    delete_sum (fun j => stake (singlesAt L j)) i]
  simp only [sum3]
  omega

end Ternary.Noddy
