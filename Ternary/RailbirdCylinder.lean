import Ternary.RailbirdCells

/-! An order gap of at least 160 on the same partial double. -/
namespace Ternary.Railbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear

theorem cylinders (p : Twice A) (k : Nat) :
    Twice (product A (cells k)) ∧ Twice (product (cells k) A) ∧
    bit (product A (cells k))=late k (bit A) ∧ bit (product (cells k) A)=early (bit A) k := by
  have t : Even A := even p
  refine ⟨?_,?_,?_,?_⟩
  · intro w
    obtain ⟨x,y,rfl⟩ := blocks (d:=d) (k:=k) w
    rw [point_product,partition,Nat.mul_one]
    exact p x
  · intro w
    obtain ⟨x,y,rfl⟩ := blocks (d:=k) (k:=d) w
    rw [point_product,partition,Nat.one_mul]
    exact p y
  · funext w
    obtain ⟨x,y,rfl⟩ := blocks (d:=d) (k:=k) w
    rw [after_value]
    unfold bit
    rw [trace_product]
    exact high_odd (t x) (odd_partition y)
  · funext w
    obtain ⟨x,y,rfl⟩ := blocks (d:=k) (k:=d) w
    rw [before_value]
    unfold bit
    rw [trace_product,Nat.mul_comm]
    exact high_odd (t y) (odd_partition x)

theorem order_gap :
    ∃ C : List (Box 7), Twice C ∧ C.length=13 ∧
    Twice (product C (cells 7)) ∧ Twice (product (cells 7) C) ∧
    (product C (cells 7)).length=1664 ∧ (product (cells 7) C).length=1664 ∧
    save (bit (product C (cells 7)))=1696 ∧ save (bit (product (cells 7) C))≤1536 := by
  obtain ⟨C,_,p,u,w,_⟩ := Shearwater.barrier
  obtain ⟨v,r,t,z⟩ := cylinders p 7
  have b := personal (even p) p (.inr (by omega))
  obtain ⟨m,g⟩ := swap (bit C) (fun w => by unfold bit;omega)
  refine ⟨C,p,u,v,r,?_,?_,?_,?_⟩
  · rw [length_product,u,cell_count]
  · rw [length_product,u,cell_count]
  · rw [t,g];exact w
  rw [z,m]
  unfold Greylag.live at b
  rw [u,ite_eq_right (by decide : (13:Nat)≠0)] at b
  omega

end Ternary.Railbird
