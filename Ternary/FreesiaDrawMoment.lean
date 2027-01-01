import Ternary.FreesiaDrawExtend

/-! A lower bound for the mass of that fibre on average. -/
namespace Ternary.FreesiaDraw
open Cycle Lift
set_option maxHeartbeats 17170000
set_option maxRecDepth 17176

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPairs
open FreesiaScale
theorem draw_bound (X : List α) (P : List α → Prop) (k : Nat) (hq : 0<q) :
    X.length^k * amount X (k+1) P ^ q ≤
    (X.length^k)^q * total (sample q X) (fun x => amount X k (common P x)) := by
  have e := pool_moment (sample k X) (firsts X P) hq
  rw [sample_card,firsts_sum,← common_sum] at e
  exact e

theorem common_empty (P : List α → Prop) (t : List α) : common P [] t := by
  simp [common]

end Ternary.FreesiaDraw
