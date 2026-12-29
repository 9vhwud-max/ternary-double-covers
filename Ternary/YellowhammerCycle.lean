import Ternary.OropendolaQuote

/-! Seven clashing rows obtained by directing the cyclic tournament. -/
namespace Ternary.Yellowhammer
open Lower Chart
set_option maxHeartbeats 3090000
set_option maxRecDepth 4096

open Greylag Rosella Piculet
def cycle (j i : Fin 7) : Mode :=
  if i=j then 0 else if (i.val+7-j.val)%7≤3 then 1 else 2

def base : List (Row (Fin 7)) := (List.finRange 7).map cycle

theorem length : base.length=7 := by simp [base]

theorem pairs (i j : Fin 7) (e : i≠j) : Clash (cycle i) (cycle j) := by
  unfold Clash
  revert i j;decide

theorem clear : base.Pairwise Clash := by
  rw [base,List.pairwise_map]
  exact List.Pairwise.imp (fun {a b} h => pairs a b h)
    (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange 7))

theorem minus (i : Fin 7) : Piculet.score base [(i,none)]= -2 := by
  revert i;decide

end Ternary.Yellowhammer
