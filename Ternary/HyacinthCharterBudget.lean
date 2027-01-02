import Ternary.HyacinthCharterFence

/-! Both the cap and the mode of observation may depend on the row. -/
namespace Ternary.HyacinthCharter
open Cycle Lift
set_option maxHeartbeats 18440000
set_option maxRecDepth 18446

open Lower Chart FuchsiaRule
open HyacinthScale HyacinthAtom HyacinthProfile HyacinthIntegral
open HyacinthRow HyacinthPopulation
open FuchsiaTransfer (CoMarks)
open FuchsiaSelect (flag)
open GentianVolume (volume)
variable {n q m Y Z H R t a l : Nat} {v : Bool} {α : Type}
variable {g : Box n → Box n → Bool} {B C : Box n} {A : List (Box n)} {x : Window n}
open HyacinthVertex
open HyacinthIncident
open HyacinthReceipt
open HyacinthSampling
open GentianChannels (span)
open GentianZone (within)
open GentianVariance (singles)
open HyacinthSelective
def Budget (g : Box n → Box n → Bool) (A : List (Box n))
    (Y : Nat) (z : Box n → Nat) :=
  ∀ B∈A, ∀ H, H≤A.length → Y*localTest g A (debit H) B≤H*z B

theorem rows {z : Box n → Nat}
    (p : ∀ B∈A, ∃ v l t R, Fence v a l t g A B ∧ 0<R ∧ singles B≤R^2 ∧
      l*(2*t+R)*2^n≤z B) : Budget g A (2*a) z := by
  intro B h H _
  obtain ⟨v,l,t,R,f,r,s,b⟩ := p B h
  exact Nat.le_trans (fence H f r s) (Nat.mul_le_mul_left _ b)

end Ternary.HyacinthCharter
