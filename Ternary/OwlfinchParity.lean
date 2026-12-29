import Ternary.OwlfinchParts

/-! Odd incidence at a split forces at least K-1 disagreements. -/
namespace Ternary.Owlfinch
open Lower Chart
set_option maxHeartbeats 4310000
set_option maxRecDepth 4316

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
variable {C : List (Box d)}
theorem parts (b : Box d) (x : Window d) (i : Fin d) (A : List (Box d)) :
    duos A (fun c a => differs i b c a*together x b c a) =
      sideSum A b x i*total A (outside b x i) := by
  unfold sideSum
  rw [←Owlfinch.paired]
  · apply Sittella.pairs_eq
    intro c _ a _
    rcases flag i b c with t|t <;> rcases flag i b a with z|z <;>
      simp [differs,together,outside,t,z,Nat.mul_comm]
  intro c
  rcases flag i b c with t|t <;> simp [outside,t]

theorem cut_floor (p q : Nat) (a : (p+q)%2=0) :
    (p+q-1)*(p%2)≤p*q := by
  by_cases z : p%2=0
  · simp [z]
  rw [show p%2=1 by omega,Nat.mul_one]
  have s := Nat.mul_le_mul_right (q-1) (show 1≤p by omega)
  rw [Nat.one_mul,Nat.mul_sub,Nat.mul_one] at s
  have t := Nat.mul_le_mul_left p (show 1≤q by omega)
  rw [Nat.mul_one] at t
  omega

theorem cut (u : Waterthrush.bit b A x=0) (i : Fin d) :
    (marks b A x-1)*localBit A b x i ≤
      duos A (fun c a => differs i b c a*together x b c a) := by
  rw [parts,←complete b x i,localBit]
  apply cut_floor
  rw [complete]
  exact u

end Ternary.Owlfinch
