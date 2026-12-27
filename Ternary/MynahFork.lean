import Ternary.MynahCoil

/-! Five units on four genuinely hot coordinates. -/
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


def forked : List (Box 4) :=
  [(.omitOne 0, .omitOne 1, .omitOne 0, .omitOne 0, ()),
   (.omitOne 0, .omitOne 2, .omitOne 0, .omitOne 0, ()),
   (.omitOne 1, .omitOne 0, .omitOne 1, .omitOne 0, ()),
   (.omitOne 1, .omitOne 0, .omitOne 2, .omitOne 0, ()),
   (.omitOne 2, .omitOne 0, .omitOne 0, .omitOne 1, ()),
   (.omitOne 2, .omitOne 0, .omitOne 0, .omitOne 2, ())]

def forkedWin (i : Fin 4) : Window 4 :=
  if i=0 then (none, some 1, some 1, some 1, ()) else
  if i=1 then (some 1, none, some 1, some 1, ()) else
  if i=2 then (some 0, some 1, none, some 1, ()) else
  (some 0, some 1, some 1, none, ())

theorem forked_even : FlareCut.Balanced forked := by
  rintro ⟨a,b,c,d,⟨⟩⟩
  revert a b c d
  decide +kernel

theorem forked_hot : ∀ i, Hot forked i (forkedWin i) := by
  unfold Hot
  decide +kernel

theorem forked_cost : total (List.finRange 4) (least forked)=5 := by decide +kernel

end Ternary.Mynah
