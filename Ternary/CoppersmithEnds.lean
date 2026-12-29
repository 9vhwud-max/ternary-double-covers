import Ternary.CoppersmithSpare

/-! Count unmarked ends only on rows containing marks. -/
namespace Ternary.Coppersmith
open Lower Chart
set_option maxHeartbeats 4220000
set_option maxRecDepth 4226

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

def spareEnd (L : List (Box d)) (x : Window d) (b c : Box d) :=
  if Active.count L x=0 then 0 else lit x b c-endMark x b c

theorem ends_row (h : Double L) (x : Window d) :
    duos L (fun b c => endMark x b c+endMark x c b)=Active.count L x := by
  simpa only [Nat.one_mul,Active.count] using at_window (Sandgrouse.partial_of_full h) x (fun _ => 1)

theorem split_end (x : Window d) (b c : Box d) :
    (lit x b c-endMark x b c)+(lit x c b-endMark x c b)+
      (endMark x b c+endMark x c b)=2*lit x b c := by
  have t (b c : Box d) : endMark x b c≤lit x b c := by
    have e : oddHit x b=0 ∨ oddHit x b=1 := by unfold oddHit;omega
    rcases e with e|e <;> simp [endMark,e]
  have := t b c
  have z := t c b
  rw [litSwap x c b] at z ⊢
  omega

theorem row_spare (h : Double L) (x : Window d) :
    duos L (fun b c => spareEnd L x b c+spareEnd L x c b)=spare L x := by
  by_cases z : Active.count L x=0
  · have zero (A : List (Box d)) : duos A (fun _ _ => 0)=0 := by
      induction A with
      | nil => rfl
      | cons a A ih => simp only [duos,total_const,Nat.zero_mul,ih,Nat.zero_add]
    simp [spareEnd,spare,z,zero]
  have p := Sittella.pairs_eq (L:=L) (fun b _ c _ => split_end x b c)
  rw [Crestedlark.add,ends_row h,Mangotree.scale] at p
  simp only [spare,spareEnd,z,ite_false]
  omega

end Ternary.Coppersmith
