import Ternary.SkatebirdSwitch

/-! Each visible omission class still contributes an odd crossing count. -/
namespace Ternary.Skatebird
open Lower Chart
set_option maxHeartbeats 4170000
set_option maxRecDepth 4176

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {i : Fin d} {v : Fin 3} {u : Cut}

open DawnMix HaloAxis HaloLiftAxis KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
variable {U : List (Box (d+1))} {j : Fin (d+1)} {k : Fin 3}

theorem projected (x : Window d) (j : Fin (d+1)) (u : Cut) (b : Box (d+1)) :
    oddHit (extendAt x j u) b = shows u (axis b j)*oddHit x (shrink b j) := by
  have h := Treecreeper.count_cut [b] j u x
  simp only [Active.count,take_price] at h
  simpa [total] using h

theorem marked_sum (G : Switch (d+1)) (U : List (Box (d+1))) (j : Fin (d+1))
    (x : Window d) (w : v≠k) :
    CometInd.charge (colour G j (extendAt x j (some k)) v) U (extendAt x j (some k)) =
      Active.count (Fernbird.column U j v) x := by
  have g : shows (some k) (.omitOne v)=1 := by
    revert w
    revert v k;decide
  simp only [CometInd.charge,Active.count,signal,Fernbird.column,bucketSum]
  apply congrArg (total U)
  funext b
  by_cases e : axis b j=.omitOne v
  · simp [projected,e,g]
  simp [e]

theorem pass (h : Double U) (G : Switch (d+1))
    (p : Pressure U j (extendAt x j none)) (w : v≠k) :
    duos U (cross (colour G j (extendAt x j (some k)) v) (extendAt x j (some k)))%2=1 := by
  have m := (Browncreeper.of_double h).balanced
  have a := (Weka.exact_test m x j).mp p
  apply crossing h _ (colour_limit G j _ v)
  rw [marked_sum G U j x w,Fernbird.common m a.1 v]
  exact a.2

end Ternary.Skatebird
