import Ternary.BronzeeyePath

/-! Only shared axes reaching genuine exits retain a surcharge. -/
namespace Ternary.Bronzeeye
open Lower Chart
set_option maxHeartbeats 4200000
set_option maxRecDepth 4206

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

noncomputable def active (L : List (Box d)) (i : Fin d) (b c : Box d) :=
  if samePair (axis b i) (axis c i)=1 ∧ Route L i b then 1 else 0

noncomputable def width (L : List (Box d)) (b c : Box d) := sumI (fun i => active L i b c)

theorem charge (u : b∈L) (v : c∈L) (i : Fin d) :
    drain (blocked L) i b c =
      2*(active L i b c*supply b c+active L i c b*supply c b) := by
  unfold drain
  split
  · rename_i m
    have n := (same_side (axis c i) (axis b i)).trans m
    have r : (if blocked L i b=blocked L i c then 0 else passage b c)=0 := by
      by_cases g : passage b c=0
      · simp [g]
      simp [agree u v m (Nat.pos_of_ne_zero g)]
    rw [network,r]
    by_cases x : Route L i b <;> by_cases y : Route L i c <;>
      simp [blocked,active,m,n,x,y]
  rename_i m
  have n : samePair (axis c i) (axis b i)≠1 := fun e =>
    m ((same_side _ _).trans e)
  rw [end_free i b v,end_free i c u]
  simp [active,m,n]

theorem real_cost (u : b∈L) (v : c∈L) :
    cutBill (blocked L) b c =
      2*(width L b c*supply b c+width L c b*supply c b) := by
  unfold cutBill width
  simp only [charge u v,sumI_add,sumI_mul,Crestedlark.multiply]

theorem shared (b c : Box d) :
    sumI (fun i => samePair (axis b i) (axis c i))=common b c := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change samePair b.1 c.1+sumI (fun i => samePair (axis b.2 i) (axis c.2 i))=_
    rw [ih]
    rfl

theorem below (L : List (Box d)) (b c : Box d) : width L b c≤common b c := by
  rw [←shared]
  apply sumI_mono
  intro i
  unfold active
  split <;> omega

end Ternary.Bronzeeye
