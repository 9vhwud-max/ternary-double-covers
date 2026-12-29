import Ternary.WaterthrushHalf

/-! The union of each family of cells is itself one proper box. -/
namespace Ternary.Silverwing
open Lower Chart
set_option maxHeartbeats 4290000
set_option maxRecDepth 4296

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
/-- A sublist of cells is packed if its union, counted exactly once, is a proper box. -/
def Packed (b : Box d) (A : List (Box d)) :=
  ∃ a : Box d, ∀ x : Window d, total A (trace x b)=vol x a

noncomputable def width (b : Box d) (A : List (Box d)) := total A (adj b)

theorem parity (b : Box d) (A : List (Box d)) (x : Window d) :
    Waterthrush.bit b A x = total A (trace x b)%2 := by
  exact totalMod A (trace x b)

theorem bit_mass (u : Packed b A) :
    census 1 1 (Waterthrush.bit b A) = 2^d := by
  obtain ⟨a,p⟩ := u
  have t : Waterthrush.bit b A=fun x => oddHit x a :=
    funext fun x => by rw [parity,p];rfl
  rw [t,odd_count]

theorem bit_single (u : Packed b A) (v : Waterthrush.bit b A x=1) :
    marks b A x=1 := by
  obtain ⟨a,p⟩ := u
  have t := v
  rw [parity,p] at t
  have g : marks b A x≤total A (trace x b) := by
    unfold marks
    exact total_le A _ _ (fun c _ => by unfold lit;omega)
  rw [p,Stoneturner.one t] at g
  unfold Waterthrush.bit at v
  omega

theorem mark_cap (b : Box d) (A : List (Box d)) :
    census 1 1 (marks b A)=2^d*width b A := by
  have e : marks b A=fun x => total A (fun c => lit x b c) := rfl
  rw [e,census_total 1 1 A (fun x c => lit x b c)]
  simp only [all_hits,Mangotree.capacity,total_scale,width]

theorem positive (u : Packed b A) : 1≤width b A := by
  have e := census_mono 1 1 (fun x : Window d =>
    show Waterthrush.bit b A x ≤ marks b A x by unfold Waterthrush.bit;omega)
  change census 1 1 (Waterthrush.bit b A)≤census 1 1 (marks b A) at e
  rw [bit_mass u,mark_cap] at e
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  simpa only [Nat.mul_one] using e

end Ternary.Silverwing
