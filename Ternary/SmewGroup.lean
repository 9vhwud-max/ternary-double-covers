import Ternary.SmewIndividual

/-! Aggregate over all centers without losing the joint counts. -/
namespace Ternary.Smew
open Lower Chart
set_option maxHeartbeats 4340000
set_option maxRecDepth 4346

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
open Owlfinch
open Seagull
open Beardedreedling
def balance (k : Nat) (L : List (Box d)) (b : Box d) (x : Window d) :=
  2*polarity L b x+k*(2*oddHit x b)-k*total L (lit x b)

def localBill (k : Nat) (L : List (Box d)) (b : Box d) :=
  census 1 1 (balance k L b)

theorem local_eq (h : Double L) (w : L.Perm (b::A)) (k : Nat) :
    localBill k L b=budget k b A := by
  unfold localBill budget
  apply congrArg
  funext x
  rw [balance,remove_self w,total_perm w,total_cons,remainder,rest h w]
  have z : lit x b b=oddHit x b := by rw [lit,loop];rfl
  rw [z,marks,Nat.mul_add,Nat.mul_left_comm k 2]
  omega

noncomputable def pairLoad (k : Nat) (L : List (Box d)) :=
  total L (fun b => cross k b (L.erase b))

theorem group (h : Double L) (k : Nat) :
    total L (localBill k L) ≤ 2*duos L Turnstone.entropy+2*pairLoad k L := by
  have f (b) (m : b∈L) :
      localBill k L b ≤ 2*total L (entropyAt b)+2*cross k b (L.erase b) := by
    have p := List.perm_cons_erase m
    rw [local_eq h p,total_perm p,total_cons]
    have := individual h p k
    unfold localEntropy at this
    omega
  have s := total_le L _ _ f
  rw [total_plus,total_scale,total_scale,Tuftedduck.aggregate L entropyAt] at s
  have z (b : Box d) : entropyAt b b=0 := by simp [entropyAt,Whipbird.loop_depth]
  simp only [z,total_const,Nat.zero_mul,Nat.zero_add] at s
  exact s

end Ternary.Smew
