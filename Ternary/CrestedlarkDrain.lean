import Ternary.CrestedlarkOutlet

/-! Decompose every tariff into its unavoidable incidence entropy and a cut. -/
namespace Ternary.Crestedlark
open Lower Chart
set_option maxHeartbeats 4190000
set_option maxRecDepth 4196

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

noncomputable def drain (r : Layout d) (i : Fin d) (b c : Box d) :=
  if samePair (axis b i) (axis c i)=1 then 2*leak b c (r i b) (r i c)
  else (if r i b then splits i b c*slack b c else 0)+
       (if r i c then splits i c b*slack c b else 0)

theorem price_split (r : Layout d) (i : Fin d) (b c : Box d) :
    Mangotree.cost r i b c =
      2*(splits i b c*headcount b c + splits i c b*headcount c b)+drain r i b c := by
  unfold Mangotree.cost drain
  split
  · rename_i m
    obtain ⟨e,a,z⟩ := common_only m
    simp [splits,Stoneturner.drop,same_side (axis c i) (axis b i),m,a,z]
  rename_i m
  have l := Stoneturner.column (axis b i) (axis c i)
  have t : samePair (axis b i) (axis c i)=0 := l.2.2.2.resolve_right m
  have e : splits i b c=isPair (axis b i) := by simp [splits,Stoneturner.drop,t]
  have v : splits i c b=isPair (axis c i) := by
    simp [splits,Stoneturner.drop,same_side (axis c i) (axis b i),t]
  rw [←e,←v,out_cost,out_cost]
  omega

noncomputable def cutBill (r : Layout d) (b c : Box d) := sumI (fun i => drain r i b c)

theorem multiply (f : Fin d → Nat) (z : Nat) : sumI (fun i => f i*z)=sumI f*z := by
  simp only [Nat.mul_comm _ z,sumI_mul]

theorem fixed_base (r : Layout d) (b c : Box d) :
    tariff r b c=2*entropy b c+cutBill r b c := by
  unfold tariff cutBill entropy
  simp only [price_split,sumI_add,sumI_mul,multiply,resolution]

end Ternary.Crestedlark
