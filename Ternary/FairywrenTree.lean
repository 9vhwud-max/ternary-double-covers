import Ternary.FairywrenMerge

/-! A sufficient average degree of 26/5 for recursive partitions of individual vertices. -/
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
inductive Cascade (b : Box d) : List (Fin d) → List (Box d) → Prop where
  | stop {I : List (Fin d)} {A : List (Box d)} : Packed b A → Terminal I b A → Cascade b I A
  | divide {I : List (Fin d)} {L A B : List (Box d)} {i : Fin d} : L.Perm (A++B) → Packed b L → FullSplit b L i → i∉I →
      Cascade b (i::I) A → Cascade b (i::I) B → Cascade b I L

theorem certificate (h : Cascade b I A) : Good I b A := by
  induction h with
  | stop a t => exact leaf t a
  | divide w a f z _ _ r t => exact fork w a f z r t

def Recursive (L : List (Box d)) :=
  ∀ (b : Box d) (A : List (Box d)), L.Perm (b::A) → Cascade b [] A

theorem efficient (v : Recursive L) : Efficient L := by
  intro b A w
  obtain ⟨_,q,_,s,_⟩ := certificate (v b A w)
  rw [Silverwing.start,width] at s
  omega

theorem bound (h : Double L) (v : Recursive L) :
    24*2^d≤11*L.length+5*CometInd.edges L :=
  efficient_bound h (efficient v)

theorem degree (h : Double L) (v : Recursive L)
    (u : 5*CometInd.edges L≤13*L.length) : 2^d≤L.length :=
  Waterthrush.sufficient h (efficient v) u

end Ternary.Fairywren
