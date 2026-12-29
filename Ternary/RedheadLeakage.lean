import Ternary.RedheadDirections

/-! Marked end incidences across different keys cost at most three times the imbalance. -/
namespace Ternary.Redhead
open Lower Chart
set_option maxHeartbeats 4370000
set_option maxRecDepth 4376

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola Forktail Stoneturner Saltator Frogmouth
variable {d : Nat} {x y : Window d} {a b c : Box d} {L A B : List (Box d)}
variable {s t : Side} {u : Cut} {k : Nat}
open Chart.Step Mangotree Duskywing Coppersmith Crestedlark Turnstone
noncomputable def spill (b c : Box d) :=
  if key b=key c then 0 else headcount b c

theorem crossing (h : key b≠key c) : ends b c≤3*uneven b c := by
  by_cases g : live b c
  · have v : MixedAxis b c := Classical.byContradiction (fun u => h (homogeneous_key g u))
    have s := direction v
    have t := paired c b
    have q := paired b c
    rw [←reverse_join b c] at s t
    have := ends_eq b c
    unfold ends at *
    omega
  have t : ¬live c b := by
    intro w
    have := reverse_adj b c
    simp [adj,g,w] at this
  simp [ends,null_end g,null_end t]

theorem pair_bill (b c : Box d) : spill b c+spill c b≤3*uneven b c := by
  by_cases v : key b=key c
  · rw [spill,spill,ite_eq_left v,ite_eq_left v.symm];omega
  simpa only [spill,v,Ne.symm v,ite_false,ends] using crossing v

noncomputable def runoff (L : List (Box d)) (b : Box d) := total L (spill b)

theorem leakage (L : List (Box d)) :
    total L (runoff L)≤3*duos L uneven := by
  unfold runoff
  rw [Tuftedduck.aggregate L spill]
  have z (b : Box d) : spill b b=0 := by simp [spill]
  simp only [z,total_const,Nat.zero_mul,Nat.zero_add]
  rw [←Mangotree.scale]
  exact Pinkfoot.duo_le (fun b _ c _ => pair_bill b c)

end Ternary.Redhead
