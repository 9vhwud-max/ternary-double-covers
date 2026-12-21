import Ternary.FoldModel
import Ternary.FoldJoint

namespace Ternary.FoldEx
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

theorem size : L.length = 353 := by
  have h : (Active.Wheel.fill pad).length = 40 ∧ (Active.Wheel.fill gap).length = 79 := by
    decide +kernel
  have y : tiles.length = 18 := by rfl
  have layerLength (s : Side) (A : List (Box 5)) : (layer s A).length = A.length :=
    List.length_map (f:=fun t => (show Box 6 from (s,t)))
  simp only [L,List.length_append,layerLength,empty,raw,y,h.1,h.2]

theorem sharp : Span.Odd (secondaries L x b c Fin.succ) (colour5 x b c Fin.succ) ∧
    ∃ D : List (Box 6), (∀ t ∈ D, t ∈ L ∧ NewBox x b c t Fin.succ) ∧
      (D.map (colour5 x b c Fin.succ)).Nodup ∧ 6 ≤ D.length := by
  obtain ⟨D,m,n,_,len,_⟩ := sixCodes peak cycle noPanel
  exact ⟨jointOdd peak cycle noPanel,D,m,n,len⟩

end Ternary.FoldEx
