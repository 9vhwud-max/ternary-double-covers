import Ternary.EgretColumns

/-! The first two prices at a matched axis. -/
namespace Ternary.Egret
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel Petrel
open Zinc (Keeps)
open Spruce (tri)
variable {B : List (Box 5)} {A : List (Box 6)} {r s i j a b k l : Fin 6} {v w u : Z}
theorem Mates.floor (m : Mates A i j) (F : Fork A r s) (f : Frame r s i j a b) :
    cost A i=112 ∨ 118≤cost A i := by
  obtain ⟨v,w,u,p,q,t,_,_,_,_,h⟩ := m.matrix F f
  have := odd3 F m.left v; have := odd3 F m.left w; have := odd3 F m.left u
  have := bill3 A i p q t
  rcases h with h|h|h <;> omega

/-- A cost-112 row has two minimum matching children. -/
theorem Mates.least (m : Mates A i j) (F : Fork A r s) (f : Frame r s i j a b)
    (lo : cost A i=112) :
    ∃ v w u : Z, w≠v ∧ u≠v ∧ w≠u ∧ Post A i j w ∧ Post A i j u ∧
      col A i v=7 ∧ rows A i v=4 ∧ Y A i j v=2 := by
  obtain ⟨v,w,u,p,q,t,_,l,y,z,h⟩ := m.matrix F f
  have := odd3 F m.left v; have := odd3 F m.left w; have := odd3 F m.left u
  have := bill3 A i p q t
  have hc : col A i v=7 ∧ rows A i v=4 ∧ col A i w=3 ∧ rows A i w=8 ∧
      col A i u=3 ∧ rows A i u=8 := by rcases h with h|h|h <;> omega
  obtain ⟨v1,v2,w1,w2,u1,u2⟩ := hc
  exact ⟨v,w,u,p,q,t,post_of F m.left f.ij y w1 w2,post_of F m.left f.ij z u1 u2,v1,v2,l⟩

theorem Mates.next (m : Mates A i j) (F : Fork A r s) (f : Frame r s i j a b)
    (lo : cost A i≤118) :
    ∃ w : Z, Post A i j w := by
  obtain ⟨v,w,u,p,q,t,_,_,y,z,h⟩ := m.matrix F f
  have := odd3 F m.left v; have := odd3 F m.left w; have := odd3 F m.left u
  have := bill3 A i p q t
  have hc : (col A i w=3 ∧ rows A i w=8) ∨ (col A i u=3 ∧ rows A i u=8) := by
    rcases h with h|h|h <;> omega
  rcases hc with ⟨l,e⟩|⟨l,e⟩
  · exact ⟨w,post_of F m.left f.ij y l e⟩
  · exact ⟨u,post_of F m.left f.ij z l e⟩

end Ternary.Egret
