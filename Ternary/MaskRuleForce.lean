import Ternary.MaskRuleTip

/-! Every uncharged vertex forces its companion through the tip. -/
namespace Ternary.MaskRule
open Cycle Lift
set_option maxHeartbeats 9060000
set_option maxRecDepth 9066

open Marshjay
open Larkjay (put same)
open Rustywing (Hue)
open Rainjay (alt away observe)
open Reedjay (sample)
open Snowjay (word form input)
open Waterjay (coord)
open MaskSource (mask)
open MaskPower (Wide)
variable {d : Nat}
open MaskWeight (gather)
open MaskShare (contact test flip edge turn still twice fixed)
open MaskFlow (base apex only)
open MaskQuery (spans stays crosses)
open MaskProbe (debt fee invoice burden)
noncomputable def row (L : List (Box d)) (e : Colors d) (b : Box d) (y : Bits d) :=
  gather (List.finRange d) (fun i => debt L e y i b)

theorem force {L : List (Box d)} (h : Double L) {e : Colors d} {y : Bits d}
    {b : Box d} (m : b∈L) (p : base e y b=1) (w : Wide (mask e b))
    (z : row L e b y=0) :
    ∃ c∈L, base e y c=1 ∧ contact c (tip e b y)=1 := by
  obtain ⟨c,n,q,k⟩ := MaskGrid.other h m p
  refine ⟨c,n,q,(test _ _).mpr ?_⟩
  intro i
  cases r : mask e b i
  · simp only [tip,r,Bool.false_eq_true,ite_false]
    exact (test _ _).mp q i
  have v : debt L e y i b≤row L e b y :=
    MaskWeight.minor (List.finRange d) (fun j => debt L e y j b) (List.mem_finRange i)
  have d0 : gather L (crosses e y i)≠0 := by
    intro a
    have t := (MaskFlow.matching p).mpr r
    simp [debt,a,spans,w,stays,p,t,z] at v
  rw [k _ (MaskGrid.lower e y i)] at d0
  simp only [crosses,MaskFlow.missed p r,Nat.mul_zero,Nat.zero_add,q,Nat.one_mul] at d0
  have t : contact c (edge e y i)=1 := (MaskShare.bit _ _).resolve_left d0
  have g := (test _ _).mp t i
  simpa [edge,Larkjay.self,tip,r] using g

end Ternary.MaskRule
