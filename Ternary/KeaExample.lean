import Ternary.KeaCollapse

/-! All three possible tricoloured directions in an exact mixed cover. -/
namespace Ternary.Kea
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


def branches : List (Box 3) :=
  [(.omitOne 0,.omitOne 0,.omitOne 0,()),
   (.omitOne 1,.omitOne 1,.omitOne 0,()),(.omitOne 1,.omitOne 2,.omitOne 0,()),
   (.omitOne 2,.omitOne 0,.omitOne 1,()),(.omitOne 2,.omitOne 0,.omitOne 2,())]

def leaves : List (Box 3) :=
  [(.one 0,.one 0,.one 0,()),(.omitOne 0,.one 0,.one 0,()),
   (.one 1,.one 0,.omitOne 0,()),(.one 2,.omitOne 0,.one 0,())]

theorem branches_mixed : Mixed branches leaves := by
  rintro ⟨a,b,c,⟨⟩⟩
  revert a b c
  decide +kernel

theorem branches_full : (∀ i, Tri branches i) ∧
    branches.length=5 ∧ branches.length+leaves.length=2^3+1 := by
  unfold Tri
  decide +kernel

end Ternary.Kea
