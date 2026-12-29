import Ternary.FairywrenLeaf

/-! When both children mark, save one unit from each nonterminal child. -/
namespace Ternary.Fairywren
open Lower Chart
set_option maxHeartbeats 4300000
set_option maxRecDepth 4306

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {i : Fin d} {v : Fin 3} {u : Cut}
open Skatebird Forktail Stoneturner Saltator
variable {s t : Side}
open Mangotree Turnstone Chart.Step
variable {r : Layout d}
open Crestedlark
variable {k : Nat}
variable {p q : Nat}
open Coppersmith Duskywing
variable {A B : List (Box d)}
open Silverbill
open Waterthrush
variable {I : List (Fin d)}
open Silverwing
theorem node_mark (a : Packed b L) (f : FullSplit b L i) (z : i∉I) (x : Window d)
    (e : Waterthrush.bit b L x=1) : 1≤clipped I b L x := by
  rw [clipped,peel f z,e,bit_single a e]
  omega

theorem compensate (w : L.Perm (A++B)) (a : Packed b A) (c : Packed b B)
    (f : FullSplit b L i) (z : i∉I) (u : p≤1) (v : q≤1) (x : Window d)
    (s : Waterthrush.bit b A x=1 → p≤clipped (i::I) b A x)
    (t : Waterthrush.bit b B x=1 → q≤clipped (i::I) b B x) :
    clipped I b L x+(p+q)*bothOdd b A B x ≤
      clipped (i::I) b A x+clipped (i::I) b B x+Waterthrush.bit b L x := by
  have g := merge_score w x b (i::I)
  have e := Silverwing.overlap w b x
  rw [clipped,peel f z,mark_split w]
  unfold clipped at s t ⊢
  by_cases r : Waterthrush.bit b A x=1 ∧ Waterthrush.bit b B x=1
  · have l := bit_single a r.1
    have m := bit_single c r.2
    have j : bothOdd b A B x=1 := by simp [bothOdd,r]
    rw [j,Nat.mul_one]
    omega
  have j : bothOdd b A B x=0 := by simp [bothOdd,r]
  rw [j,Nat.mul_zero]
  omega

end Ternary.Fairywren
