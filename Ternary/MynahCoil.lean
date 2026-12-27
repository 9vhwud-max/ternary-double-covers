import Ternary.MynahShare

/-! Six units on three genuinely hot coordinates. -/
namespace Ternary.Mynah
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay Kea Lyrebird Motmot
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


def least (A : List (Box d)) (j : Fin d) :=
  min (pop A j 0) (min (pop A j 1) (pop A j 2))

def coil : List (Box 3) :=
  [(.omitOne 2, .omitOne 0, .omitOne 0, ()),
   (.omitOne 1, .omitOne 1, .omitOne 2, ()),
   (.omitOne 1, .omitOne 2, .omitOne 0, ()),
   (.omitOne 0, .omitOne 0, .omitOne 2, ()),
   (.omitOne 0, .omitOne 2, .omitOne 1, ()),
   (.omitOne 2, .omitOne 1, .omitOne 1, ())]

def coilWin (i : Fin 3) : Window 3 :=
  if i=0 then (none, some 0, some 0, ()) else
  if i=1 then (some 0, none, some 1, ()) else
  (some 0, some 0, none, ())

theorem coil_even : FlareCut.Balanced coil := by
  rintro ⟨a,b,c,⟨⟩⟩
  revert a b c
  decide +kernel

theorem coil_hot : ∀ i, Hot coil i (coilWin i) := by
  unfold Hot
  decide +kernel

theorem coil_cost : total (List.finRange 3) (least coil)=6 := by decide +kernel

end Ternary.Mynah
