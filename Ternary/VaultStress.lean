import Ternary.VaultModel
import Ternary.FoldJoint

namespace Ternary.VaultEx
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open scoped Classical
set_option maxHeartbeats 4000000


private def localM (i j k : Fin 5) :=
  Rim.area (fun r q o => N (Rim.site x b c i.succ j.succ k.succ r q o).2)

theorem mass16 (i : Fin 5) :
    let f := rot Fin.succ i
    Rim.weight L x b c (f 0) (f 1) (f 3) = 16 := by
  have w (a b' c' : Fin 5) : Rim.weight L x b c a.succ b'.succ c'.succ = localM a b' c' := by
    apply congrArg Rim.area
    funext r q o
    exact sync (Rim.site x b c a.succ b'.succ c'.succ r q o).2
  change Rim.weight L x b c (i+0).succ (i+1).succ (i+3).succ = 16
  rw [w];revert i;decide +kernel

theorem thinAll (i : Fin 5) : ThinWing L x b c (rot Fin.succ i) := by
  have w := cycle.spin i
  rcases wing_cases peak w (fun t => noPanel i (t.span peak w)) with h|h
  · exact h
  have m := h.1
  rw [mass16] at m
  exact False.elim ((by decide : ¬(24:Nat) ≤ 16) m)

end Ternary.VaultEx
