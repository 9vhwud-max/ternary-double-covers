import Ternary.StriatedfinchDigits

/-! The complete binomial census of exposed splits on marks of an edge. -/
namespace Ternary.Striatedfinch
open Lower Chart
set_option maxHeartbeats 4250000
set_option maxRecDepth 4256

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
open Coppersmith
open Broadwing
theorem distribution (b c : Box d) (g : Nat → Nat) :
    census 1 1 (fun x => test g x b c)=
      headcount b c*cube (Saltator.depth b c) g := by
  induction d generalizing g with
  | zero =>
    change g 0*1=1*g 0
    simp
  | succ d ih =>
    obtain ⟨s,b⟩ := b
    obtain ⟨t,c⟩ := c
    rw [coupled _ (fun x => test g x b c) (fun x => test (fun n => g (1+n)) x b c)
      (coeff s t 0) (coeff s t 1) (fun u x => extend_test s t u g x b c)]
    obtain ⟨r,z,w⟩ := digits s t
    rw [ih,ih,z,w,(recurrent s t b c).1,Saltator.depth]
    rcases r with r|r
    · simp [r,Nat.mul_assoc]
    rw [r,Nat.one_mul,Nat.add_comm 1,cube,Nat.mul_add]
    simp only [Nat.mul_assoc]

end Ternary.Striatedfinch
