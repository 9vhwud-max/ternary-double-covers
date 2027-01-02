import Ternary.JasmineSurfaceTwo

/-! Pair the tests at the same list of owners. -/
namespace Ternary.JasmineReach
open Cycle Lift
set_option maxHeartbeats 19160000
set_option maxRecDepth 19166

open Lower Chart
open JasmineSignal JasmineScale JasminePrice
open GentianLedger (kept_eq)
open GentianVariance (singles)
open HyacinthVertex HyacinthSampling
variable {n r l j D c q H t : Nat} {B C : Box n} {A L : List (Box n)}
variable {g : Box n → Box n → Bool} {x : Window n}
open JasmineQuota
open JasmineCollect
open JasmineDrift JasmineTotal
open JasmineGrowth
open FuchsiaSelect (flag)
open FuchsiaLocal (part)
open GentianVolume (volume)
open HyacinthIncident (Event)
open HyacinthRow
open JasmineProduct
open JasmineBudget
open JasmineNext
open JasmineRaise
open JasmineLift
variable {g' : Box n → Box n → Bool}
open JasmineSurface
def Separate (g g' : Box n → Box n → Bool) :=
  (∀ B, g B B=false) ∧ (∀ B, g' B B=false) ∧
  ∀ B C, g B C=true → g' B C=false

theorem split (e : Separate g g') (H : Nat) (L : List (Box n)) :
    total L (fun B => more H (deg g L B))+total L (fun B => more H (deg g' L B)) ≤
      bill H L.length + bill (2*H+1) L.length := by
  let k := more (H+1) L.length+more (2*H+2) L.length
  have z : ∀ U : List (Box n), (∀ B∈U, B∈L) →
      total U (fun B => more H (deg g L B))+total U (fun B => more H (deg g' L B))≤
      k*U.length := by
    intro U
    induction U with
    | nil => simp
    | cons B U ih =>
      intro a
      have f := two H (deg g L B) (deg g' L B) L.length
        (disjoint (e.1 B) (e.2.1 B) (e.2.2 B) (a B (by simp)))
      rw [total_cons,total_cons,Nat.add_add_add_comm,List.length_cons,Nat.mul_succ,
        Nat.add_comm (k*_)]
      exact Nat.add_le_add f (ih (fun C m => a C (by simp [m])))
  apply Nat.le_trans (z L (fun _ w => w))
  unfold k more bill
  split <;> split <;> simp_all <;> omega

end Ternary.JasmineReach
