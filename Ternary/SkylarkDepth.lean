import Ternary.SkylarkLift
import Ternary.KestrelThreshold

/-! Parametrize the depth loss by two integers. Only one histogram can have depth 758 at size 78. -/
namespace Ternary.Skylark
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096


open Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch

variable {L : List (Box 6)}

def W (L : List (Box 6)) := total L (fun x => 6+pairs x)

theorem depth_identity (h : Double L) :
    32*W L + phi (C L 0) (C L 1) (C L 2) (C L 3) (C L 4) = 320*L.length+1458 := by
  have := size6 L; have := vol6 h
  unfold W phi
  rw [sum6 L (fun k => 6+k)]
  omega

theorem point_depth (h : Double L) (a : C L 0=2) (b : C L 1=0) :
    ∃ k v z : Nat, C L 2=12+2*k ∧ C L 3+5*k=20+2*v ∧
      C L 4+3*v=18+4*k+2*z ∧ k ≤ 8*z ∧
      C L 6+L.length=82+z ∧ W L+22+v+z=10*L.length := by
  obtain ⟨k,v,z,x,y,w,t⟩ := point_layers h a b
  have u := depth_identity h
  unfold phi at u
  have := size6 L; have := vol6 h
  exact ⟨k,v,z,x,y,w,t,by omega,by omega⟩

def apex (L : List (Box 6)) : Prop :=
  C L 2=12 ∧ C L 3=20 ∧ C L 4=18 ∧ C L 5=22 ∧ C L 6=4

theorem point_78 (h : Double L) (a : C L 0=2) (b : C L 1=0) (m : L.length=78) :
    751 ≤ W L ∧ W L ≤ 758 ∧ 4 ≤ C L 6 ∧ (W L=758 ↔ apex L) := by
  obtain ⟨k,v,z,x,y,w,t,g,r⟩ := point_depth h a b
  have u : 751 ≤ W L := (Kestrel.floor751 h (by omega)).1
  have := size6 L
  unfold apex
  omega

theorem point_loss (h : Double L) (a : C L 0=2) (b : C L 1=0) (m : L.length=78) :
    ∃ k v z : Nat, C L 2=12+2*k ∧ C L 3+5*k=20+2*v ∧
      C L 4+3*v=18+4*k+2*z ∧ C L 5+k+3*z=22+v ∧ C L 6=4+z ∧
      W L+v+z=758 ∧ k ≤ 8*z ∧ v+z ≤ 7 := by
  obtain ⟨k,v,z,x,y,w,t,g,r⟩ := point_depth h a b
  have u := (point_78 h a b m).1
  have := size6 L
  exact ⟨k,v,z,x,y,w,by omega,by omega,by omega,t,by omega⟩

end Ternary.Skylark
