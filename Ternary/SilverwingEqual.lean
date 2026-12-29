import Ternary.SilverwingPacked

/-! Exactly half the edge-mark budget is shared between two sibling groups. -/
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
theorem sum_append {α : Type} (A B : List α) (f : α → Nat) :
    total (A++B) f=total A f+total B f := by
  induction A with
  | nil => simp [total]
  | cons a A ih => rw [List.cons_append,total_cons,ih,total_cons,Nat.add_assoc]

theorem split_sum {α : Type} {L A B : List α} (w : L.Perm (A++B)) (f : α → Nat) :
    total L f=total A f+total B f := by rw [total_perm w,sum_append]

theorem root (h : Double L) (w : L.Perm (b::A)) : Packed b A := by
  refine ⟨b,fun x => ?_⟩
  have t := CometInd.row h x b
  rw [total_perm w,total_cons,loop] at t
  omega

theorem width_split (w : L.Perm (A++B)) (b : Box d) :
    width b L=width b A+width b B := split_sum w _

theorem mark_split (w : L.Perm (A++B)) (b : Box d) (x : Window d) :
    marks b L x=marks b A x+marks b B x := split_sum w _

def bothOdd (b : Box d) (A B : List (Box d)) (x : Window d) :=
  if Waterthrush.bit b A x=1 ∧ Waterthrush.bit b B x=1 then 1 else 0

theorem overlap (w : L.Perm (A++B)) (b : Box d) (x : Window d) :
    Waterthrush.bit b L x+2*bothOdd b A B x =
      Waterthrush.bit b A x+Waterthrush.bit b B x := by
  unfold bothOdd Waterthrush.bit
  rw [mark_split w]
  split <;> omega

theorem halved (w : L.Perm (A++B)) (p : Packed b L) (u : Packed b A) (v : Packed b B) :
    2*census 1 1 (bothOdd b A B)=2^d := by
  have t := congrArg (census 1 1) (funext fun x => Silverwing.overlap w b x)
  rw [census_add,census_mul,census_add,bit_mass p,bit_mass u,bit_mass v] at t
  omega

end Ternary.Silverwing
