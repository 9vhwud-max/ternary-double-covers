import Ternary.BalanceBothTypes

/-! Reindexing by any exhaustive list of six slots preserves all prices. -/
namespace Ternary.BalanceBoth
open Cycle Lift
set_option maxHeartbeats 8440000
set_option maxRecDepth 8446

open Rustywing (Hue)
open Marshjay (Bits Colors)
open Bronzejay (Six Atlas Twice)
open TagProjection
open BalanceRigid (Grid Signed mass good bad)
open BalanceMatch (at3 Physical)
open BalanceExtend (Positive Cheap)
variable {d : Nat}
open BalanceSpread (Cell Profile Data Fees applyAt charge scale Test Cap refute)
def Lists (p : Six → Six) := [p 0,p 1,p 2,p 3,p 4,p 5].Nodup

theorem remap (p : Six → Six) (n : Lists p) (f : Six → Nat) :
    sum6 (fun s => f (p s))=sum6 f := by
  let H := fun s x => if x=p s then f x else 0
  have q (s : Six) : sum6 (H s)=f (p s) := by
    have a : H s=(fun x => if x=p s then f (p s) else 0) := by
      funext x
      by_cases e : x=p s
      · simp [H,e]
      simp [H,e]
    rw [a,one6]
  have r : (fun x => sum6 (fun s => H s x))=f := by
    funext x
    have b := TagGap.exhaust n x
    unfold Lists at n
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at n
    simp only [sum6,H]
    rcases b with k|k|k|k|k|k <;> subst x <;> simp_all <;> grind
  have a (x : Six → Six → Nat) :
      sum6 (fun s => sum6 (x s))=sum6 (fun t => sum6 (fun s => x s t)) := by
    simp only [sum6]
    omega
  conv =>
    lhs
    arg 1
    ext s
    rw [←q s]
  rw [a,r]

end Ternary.BalanceBoth
