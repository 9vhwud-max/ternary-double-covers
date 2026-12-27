import Ternary.IcterineBarrier

/-! Both possible tricoloured directions occur in a four-box example. -/
namespace Ternary.Icterine
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


def diamond : List (Box 2) :=
  [(.omitOne 0,.omitOne 1,()),(.omitOne 0,.omitOne 2,()),
   (.omitOne 1,.omitOne 0,()),(.omitOne 2,.omitOne 0,())]

def pin : List (Box 2) := [(.one 0,.one 0,())]

theorem diamond_mixed : Mixed diamond pin := by
  rintro ⟨a,b,⟨⟩⟩
  revert a b
  decide +kernel

theorem two_colours_full : Tri diamond 0 ∧ Tri diamond 1 ∧
    diamond.length=4 ∧ diamond.length+pin.length=2^2+1 := by
  unfold Tri
  decide +kernel

end Ternary.Icterine
