import Ternary.HyacinthPriceSpend

/-! Uniform directional fences on an arbitrary list. -/
namespace Ternary.HyacinthSieve
open Cycle Lift
set_option maxHeartbeats 18460000
set_option maxRecDepth 18466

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
open HyacinthCharter
open HyacinthPrice
theorem constant (A : List (Box n)) (k : Nat) :
    total A (fun _ => k)=A.length*k := by
  induction A with
  | nil => simp
  | cons B A ih => rw [total_cons,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem flat (f : ∀ B∈A, Fence v a l t g A B) (r : 0<R) (d : n≤R^2) :
    Budget g A (2*a) (fun _ => l*(2*t+R)*2^n) := by
  apply rows
  intro B h
  have := GentianVariance.all_sides B
  exact ⟨v,l,t,R,f B h,r,by omega,Nat.le_refl _⟩

end Ternary.HyacinthSieve
