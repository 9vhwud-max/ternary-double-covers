import Ternary.FreesiaPaidCommon

/-! A clean binary cube forces the exponential threshold. -/
namespace Ternary.FreesiaWitness
open Cycle Lift
set_option maxHeartbeats 17370000
set_option maxRecDepth 17376

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPaint FreesiaRecord FreesiaRank FreesiaCube
variable {L : List (Box d)} {c : Window d} {A : List (List (Fin d))}
open FreesiaBinary
open FreesiaSame
open FreesiaChoose
open FreesiaPaid
theorem clean_target (w : Rows 2 A) (nd : A.flatten.Nodup)
    (u : ∀ i ∈ A.flatten, Clean L A.flatten c i)
    (h : Good L c A) (sz : A.length=r) :
    ∃ v, shares A.flatten c v ∧ 2^r≤countAt L v := by
  subst r
  refine ⟨_,stamp_shares A.flatten c (toRow (target L c A)),
    simultaneous w nd ?_ h⟩
  intro v hv b hb i hi
  exact all_pair L A.flatten c v hv b hb i ((core_iff L A.flatten c i).mpr ⟨hi,u i hi⟩)

end Ternary.FreesiaWitness
