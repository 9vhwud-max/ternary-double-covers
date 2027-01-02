import Ternary.PetuniaContextJoint

/-! Two opposite first bits force exact equality on the rest. -/
namespace Ternary.PetuniaBase
open Cycle Lift
set_option maxHeartbeats 22420000
set_option maxRecDepth 22426

open Lower Chart
open NerineEvent NerineRegion NerineBudget NerineBalance NerineSift
open NerinePaths NerineUniform NerineSupport NerineFault NerineParity
variable {α : Type} {X : List α} {x y z : α} {k n m : Nat}
variable {P Q R S T U V B G H L : List (α → Bool)}
variable {p q r s t : α → Bool}
open PeonyRead PeonySafe PeonyOrigin PeonyExtend PeonyMaximal PeonySplit
open PeonyTop PeonyCap PeonyWings PeonyGatepost PeonyRight PeonyHeld
open PeonyCode PeonySale PeonyBills PeonyTwo PeonyOverall
variable {D E F : List (Entry α)} {a b c d e f : Entry α}
open PetuniaThin
open PetuniaPair
open PetuniaContext
theorem bridge (s : Slim (a::b::D))
    (u : has a.arm q≠has a.arm r) (v : has b.arm q≠has b.arm r)
    (w : d∈D) : has d.arm q=has d.arm r := by
  have t := s.dist q r
  have i : (has a.arm q != has a.arm r)=true := bne_iff_ne.mpr u
  have j : (has b.arm q != has b.arm r)=true := bne_iff_ne.mpr v
  simp only [splits,List.filter_cons,i,j,ite_true,List.length_cons] at t
  have g : splits D q r=[] := List.eq_nil_of_length_eq_zero (by unfold splits;omega)
  have l : ¬(has d.arm q != has d.arm r)=true := List.filter_eq_nil_iff.mp g _ w
  exact Classical.byContradiction (fun z => l (bne_iff_ne.mpr z))

end Ternary.PetuniaBase
