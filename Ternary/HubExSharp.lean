import Ternary.HubExTotals
import Ternary.HubCycles

namespace Ternary.Active.Refine.Foot.Offset.HubEx
open Chart Lower Corner Cascade RG SupportCode OuterPay Cycle Front
attribute [local instance] Mixed.eachCut
variable {i j : Fin 5} {x : Window 5}

open Front.HubBox Carrier

def leftBox : Box 5 := (.omitOne 1,.omitOne 2,.omitOne 0,.omitOne 0,.omitOne 0,())
def rightBox : Box 5 := (.omitOne 2,.omitOne 1,.omitOne 1,.omitOne 1,.omitOne 1,())

theorem pair : Centre L center leftBox rightBox := by
  have t : atPoint L center = [leftBox,rightBox] := by rfl
  refine ⟨hub.1.1,by simp [t],by simp [t],?_⟩
  intro h
  have v := congrArg (fun b : Box 5 => axis b 0) h
  change Side.omitOne 1 = Side.omitOne 2 at v
  contradiction

theorem regularAt (b : Box 5) : Regular L center b := by
  intro i _ j v
  exact ⟨v,star ((fieldBit j _).symm.trans v.1.1)⟩

theorem light : Quiet L center leftBox ∧ Quiet L center rightBox := by
  constructor <;> intro i j h q ne <;> clear h q ne <;> revert i j <;> decide +kernel

theorem neighbors (i : Fin 5) :
    crowd L (flip leftBox center i) =
      if i = 0 ∨ i = 4 then 4 else if i = 3 then 3 else 2 := by
  rw [degreeAt]
  revert i; decide +kernel

theorem sharp :
    Front.rich L center = 5 ∧ balanced L center leftBox = 1 ∧ cycles L center leftBox = 9 := by
  have r : Front.rich L center = 5 := by rw [(redValue _).2]; decide +kernel
  have a : balanced L center leftBox = 1 := by
    simp only [balanced,allGold,true_and,degreeAt]
    decide +kernel
  have z := cycle_score double cap pair r (regularAt _) (regularAt _) light.1 light.2
  exact ⟨r,a,by omega⟩

end Ternary.Active.Refine.Foot.Offset.HubEx
