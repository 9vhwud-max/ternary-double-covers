import Ternary.EuphoniaLane

/-! Two square identities retain all the light and heavy slacks. -/
namespace Ternary.Euphonia
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Plover Heron Pine Auk Eider Dotterel Flamingo Gallinule
open Blackcap Cassowary Dunnock Skua Hoatzin

variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
  {i j k : Fin d} {x y z : Ink}
theorem day (h : Cell L J v) (hp : halfAt L v=1) :
    prices L J v+311450*J.length^2*degreeAt L J v+
      35803*J.length*separation (2*degreeAt L J v) J.length ≤
    J.length^3*(base+149496)+396626*J.length^2*Xantus.drift L J v := by
  have t := total_le J _ _ fun i hi => total_le J _ _ fun j hj => low_lane h hp hi hj
  simp only [total_plus,total_scale,scale_back,total_const] at t
  have e := congrArg (fun x => 35803*J.length*x)
    (Dunnock.square (2*degreeAt L J v) J.length)
  unfold prices tripleTotal degreeAt
  unfold income degreeAt at t
  unfold degreeAt at e
  grind

theorem night (h : Cell L J v) (hp : 2≤halfAt L v) :
    prices L J v+311450*J.length^2*degreeAt L J v+
      1219*degreeAt L J v*separation (10*total J (off L v)) (3*J.length) ≤
    J.length^3*(base+149496*halfAt L v)+776820*J.length^2*Xantus.drift L J v := by
  have t := total_le J _ _ fun i hi => total_le J _ _ fun j hj => high_lane h hp hi hj
  simp only [total_plus,total_scale,scale_back,total_const] at t
  have e := congrArg (fun x => 1219*degreeAt L J v*x)
    (Dunnock.square (10*total J (off L v)) (3*J.length))
  have a := degree_sum L J v
  unfold prices tripleTotal
  unfold income at t
  rw [←a] at t e ⊢
  grind

def penalty (L : List (Box d)) (J : List (Fin d)) (v : Window d) :=
  if halfAt L v=0 then defect L J v else
  if halfAt L v=1 then 35803*J.length*separation (2*degreeAt L J v) J.length
  else 1219*degreeAt L J v*separation (10*total J (off L v)) (3*J.length)

theorem point (h : Cell L J v) :
    prices L J v+311450*J.length^2*degreeAt L J v+penalty L J v ≤
    J.length^3*(base+149496*halfAt L v)+776820*J.length^2*Xantus.drift L J v := by
  by_cases f : halfAt L v=0
  · obtain ⟨e,q⟩ := vacancy_exact h f
    simp only [penalty,q,f,ite_true,Nat.mul_zero,Nat.add_zero,e]
    omega
  by_cases e : halfAt L v=1
  · have t := day h e
    simp only [penalty,e,ite_true,Nat.mul_one]
    exact Nat.le_trans t (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))) _)
  simpa only [penalty,f,e,ite_false] using night h (by omega)

end Ternary.Euphonia
