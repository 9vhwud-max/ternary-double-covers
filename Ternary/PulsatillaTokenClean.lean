import Ternary.PulsatillaFuseForm

/-! All required singleton bits and no marked pair. -/
namespace Ternary.PulsatillaToken
open Cycle Lift
set_option maxHeartbeats 24010000
set_option maxRecDepth 24016

open Lower Chart
open Marshjay (Colors Bits cut grow area)
open Rainjay (alt)
variable {d n k p t : Nat} {e : Colors d} {u : Bits d}
variable {b : Box d} {L : List (Box d)} {s : Side} {v a : Fin 3}
variable {j o : Bool} {α : Type}
open PulsatillaSignal
open PulsatillaTotal
open PulsatillaFold
open PulsatillaScalar
open PulsatillaProduct
open PulsatillaExact
open PulsatillaOdd
open PulsatillaGauge
open PulsatillaSmall
open PulsatillaTwin
open PulsatillaIntro
open PulsatillaMap
open PulsatillaMark
open PulsatillaLift
open PulsatillaFuse
theorem clean (e : Colors d) (u : Bits d) (b : Box d) :
    (votes e u b).1=1 ↔ Eligible e u b ∧ steps u b=0 := by
  induction d with
  | zero => exact ⟨fun _ => ⟨fun i => Fin.elim0 i,rfl⟩,fun _ => rfl⟩
  | succ d ih =>
    rw [votes,seed,vector,PulsatillaFuse.edges]
    rcases PulsatillaFuse.form (e 0) (u 0) b.1 with
      ⟨f,c,t⟩ | ⟨f,q,c,t⟩ | ⟨f,q,c,t⟩
    · simp only [f,c,Nat.zero_mul]; simp
    · simp [f,q,c,ih]
    · simp [f,q,c]

end Ternary.PulsatillaToken
