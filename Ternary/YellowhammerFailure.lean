import Ternary.YellowhammerCycle

/-! The one-unit single-star conclusion fails already on seven axes. -/
namespace Ternary.Yellowhammer
open Lower Chart
set_option maxHeartbeats 3090000
set_option maxRecDepth 4096

open Greylag Rosella Piculet
def model : Crane.Cuts 7 → Nat := Oropendola.price base

theorem feasible : Crane.Quote model := Oropendola.quote clear

theorem excess : model []=135 := by
  rw [model,Oropendola.root clear,length]

theorem star (i : Fin 7) : model [(i,none)]=62 := by
  have t := Oropendola.single clear i
  rw [minus] at t
  unfold model
  omega

theorem failure : ¬Crane.Standard 7 := by
  intro s
  obtain ⟨i,t⟩ := s model feasible
  rw [star] at t
  revert t;decide

end Ternary.Yellowhammer
