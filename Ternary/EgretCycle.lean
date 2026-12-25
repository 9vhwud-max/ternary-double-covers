import Ternary.EgretRelay

/-! Two reciprocal pairs force a larger sum on the four blank axes. -/
namespace Ternary.Egret
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel Petrel
open Zinc (Keeps)
open Spruce (tri)
variable {B : List (Box 5)} {A : List (Box 6)} {r s i j a b k l : Fin 6} {v w u : Z}
theorem quant (m : Mates A i j) (F : Fork A r s) (f : Frame r s i j a b) (z : cost A i<124) :
    cost A i≤118 := by
  obtain ⟨v,w,u,p,q,t,_,_,_,_,h⟩ := m.matrix F f
  have := odd3 F m.left v; have := odd3 F m.left w; have := odd3 F m.left u
  have := bill3 A i p q t
  rcases h with h|h|h <;> omega

theorem forbidden (F : Fork A r s) (f : Frame r s i j a b)
    (m : Mates A i j) (n : Mates A a b) (x : cost A i=112)
    (small : cost A a<124) : False := by
  obtain ⟨v,w,u,p,q,t,h,g,cv,lo,_⟩ := m.least F f x
  have y := quant n F f.swap small
  have inlet := n.next F f.swap y
  have h₁ := paired f m n p q t h g lo inlet
  have h₂ := paired f m n q p t.symm g h lo inlet
  have top := m.pay n F f p q t h g cv h₁ h₂
  have cap := n.short F f.swap y
  rw [Spruce.swap23, Spruce.swap12] at cap
  have sum := edges A f.ia f.ib f.ab
  rw [perm3 _ p q t,n.four] at sum
  omega

theorem tightCost (F : Fork A r s) (f : Frame r s i j a b)
    (m : Mates A i j) (n : Mates A a b) (x : cost A i=112) :
    472 ≤ cost A i+cost A j+cost A a+cost A b := by
  have := m.flip.floor F f.ijFlip
  have ca : 124≤cost A a := Nat.le_of_not_lt (forbidden F f m n x)
  have cb : 124≤cost A b := Nat.le_of_not_lt (forbidden F f.abFlip m n.flip x)
  omega

theorem noTwo (F : Fork A r s) (f : Frame r s i j a b)
    (m : Mates A i j) (n : Mates A a b) (t : C A 3=19) : False := by
  have := total6 F f t
  have hx : 98≤cost A s := F.upper_row.1
  have hy : 102≤cost A r := F.lower_row.1
  rcases m.floor F f with g₁|g₁
  · have := tightCost F f m n g₁; omega
  rcases m.flip.floor F f.ijFlip with g₂|g₂
  · have := tightCost F f.ijFlip m.flip n g₂; omega
  rcases n.floor F f.swap with g₃|g₃
  · have := tightCost F f.swap n m g₃; omega
  rcases n.flip.floor F f.swap.ijFlip with g₄|g₄
  · have := tightCost F f.swap.ijFlip n.flip m g₄; omega
  omega

end Ternary.Egret
