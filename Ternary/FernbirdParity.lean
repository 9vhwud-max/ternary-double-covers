import Ternary.BroadbillTotal

/-! At a depleted star all three omitted-letter classes have the same mark parity. -/
namespace Ternary.Fernbird
open Lower Chart
set_option maxHeartbeats 2880000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
open Treecreeper
variable {X : Path (Fin d)} {j : Fin (d+1)} {u : Cut}
open Broadbill CometInd
variable {x : Window d}
def column (L : List (Box (d+1))) (j : Fin (d+1)) (v : Fin 3) :=
  bucket L j (.omitOne v)

def flow (L : List (Box (d+1))) (j : Fin (d+1)) (x : Window d) :=
  sum3 (fun v => total (column L j v) (vol x))

theorem common (p : FlareCut.Balanced L) (a : Active.count (singles L j) x=0)
    (v : Fin 3) : Active.count (column L j v) x%2=flow L j x%2 := by
  have b := NovaCover.singleCount L j v x
  have e : Active.count (bucket L j (.one v)) x%2 =
      total (bucket L j (.one v)) (vol x)%2 := totalMod _ _
  have t : Active.count (column L j v) x%2 =
      total (column L j v) (vol x)%2 := totalMod _ _
  have m := LimeFree.balance L j v x
  have n := FlareCut.evenTotal p (extendAt x j (some v))
  unfold flow
  unfold column at t ⊢
  omega

theorem released (h : Paid L U (KiteFace.star j x))
    (z : ¬Paid (singles L j) (singles U j) x) : flow L j x%2=1 := by
  have b : Active.count (singles L j) x=0 := by
    unfold Paid NovaCover.mark at z
    split at z <;> omega
  unfold Paid NovaCover.mark at h z
  rw [NovaCover.freeCount,NovaCover.freeCount,ite_eq_left b] at h
  rw [ite_eq_left b] at z
  unfold CometCore.bit at h z
  rw [LimeFree.singleTrace] at h
  unfold flow column
  omega

theorem colour_live (p : FlareCut.Balanced L) (a : Active.count (singles L j) x=0)
    (m : flow L j x%2=1) (v : Fin 3) :
    ∃ b∈L, axis b j=.omitOne v ∧ 0<oddHit x (shrink b j) := by
  have e := common p a v
  obtain ⟨c,hc,t⟩ := witness (A:=column L j v) (x:=x) (by omega)
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
  exact ⟨b,(List.mem_filter.mp hb).1,of_decide_eq_true (List.mem_filter.mp hb).2,t⟩

end Ternary.Fernbird
