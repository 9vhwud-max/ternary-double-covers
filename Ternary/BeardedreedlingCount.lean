import Ternary.BeardedreedlingLetters

/-! Exact joint probability from split distance and incompatible fixed letters. -/
namespace Ternary.Beardedreedling
open Lower Chart
set_option maxHeartbeats 4330000
set_option maxRecDepth 4336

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
def jointCount (b c a : Box d) :=
  census 1 1 (fun x => Owlfinch.together x b c a)

theorem overlap_count (p : live b c) (q : live b a) :
    2^(distance [] b c a+clash b c a)*jointCount b c a=2^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain ⟨s,b⟩ := b
    obtain ⟨t,c⟩ := c
    obtain ⟨l,a⟩ := a
    obtain ⟨g,u⟩ := meet_head p
    obtain ⟨w,v⟩ := meet_head q
    have r : jointCount (d:=d+1) (s,b) (t,c) (l,a)=
        quad (firstWeight s t l)*jointCount b c a :=
      fourfold _ _ _ (fun u x => prefixed s t l u x b c a)
    rw [nextD,clash,r,Nat.add_add_add_comm,Nat.pow_add,Nat.pow_succ]
    calc
      _ = (2^(distance [] b c a+clash b c a)*jointCount b c a) *
        (2^(change s t l+miss s t l)*quad (firstWeight s t l)) := by ac_rfl
      _ = _ := by rw [ih u v,table s t l g w]

theorem meet_of_zero (r : clash b c a=0) : Triple b c a := by
  induction d with
  | zero => exact ⟨(),Nat.one_ne_zero,Nat.one_ne_zero,Nat.one_ne_zero⟩
  | succ d ih =>
    obtain ⟨s,b⟩ := b
    obtain ⟨t,c⟩ := c
    obtain ⟨l,a⟩ := a
    rw [clash] at r
    have v : Meet s t l := by unfold miss at r;split at r <;> first | assumption | omega
    exact Forktail.tail v (ih (by omega))

end Ternary.Beardedreedling
