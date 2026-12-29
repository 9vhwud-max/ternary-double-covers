import Ternary.PinkfootGraph
import Ternary.DawnCut

/-! Restoring a star cannot mark an unmarked third vertex on both edges. -/
namespace Ternary.Triller
open Lower Chart
set_option maxHeartbeats 3800000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Shortwing Hawkowl Forktail Duskywing
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
def Dark (a : Box d) (x : Window d) := oddHit x a=0

theorem dark_pair (j : Fin 3) (a : Box d) (x : Window d) :
    Dark (d:=d+1) (.omitOne j,a) (none,x) := by
  have e : overlap none (.omitOne j)=2 := by revert j;decide +kernel
  simp only [Dark,oddHit,vol,e]
  omega

theorem dark_lift {s l : Side} {i : Fin 3} (t : On s l (some i))
    (h : Dark (d:=d+1) (l,a) (some i,x)) :
    Dark (d:=d+1) (l,a) (none,x) := by
  cases l with
  | omitOne j => exact dark_pair j a x
  | one j =>
    have e : i=j := by
      by_cases r : i=j
      · exact r
      simp [On,Forktail.weight,Forktail.cell,Side.hit,r] at t
    subst i
    have e : overlap none (.one j)=overlap (some j) (.one j) := by clear t h;revert j;decide +kernel
    simp only [Dark,oddHit,vol,e] at h ⊢
    exact h

end Ternary.Triller
