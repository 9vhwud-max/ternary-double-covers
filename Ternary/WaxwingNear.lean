import Ternary.WaxwingRows

/-! A shared endpoint at distance k would force two distinct external neighbours. -/
namespace Ternary.Waxwing
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A B P : List (Box d)} {a b c : Box d}
variable {α : Type} {T k : Nat} {U V : List α} {r : α → α → Nat} {x y z : α}

theorem small {n : Nat} (t : 0<T) (l : 4≤k) (e : 2^k*n≤2*T) : 4*n<T := by
  have f : 16*n≤2^k*n :=
    Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by decide : 0<2) l)
  omega

theorem two_neighbours (p : Frame T r (x::y::z::V)) (s : V.length+1=k)
    (l : 4≤k) (a : 2^k*r x y=T) (b : 2^k*r x z=T)
    (c : 2^k*r y z≤2*T) :
    ∃ u∈V, ∃ v∈V, u≠v ∧ 2^k*r x u≤2*T ∧ 2^k*r x v≤2*T := by
  have e := small p.size l c
  have w := permute p (List.Perm.swap y x (z::V))
  have g := permute p ((List.Perm.cons x (List.Perm.swap z y V)).trans
    (List.Perm.swap z x (y::V)))
  obtain ⟨u,m,hu⟩ := (entry w s).2 (by rw [p.flip y x];exact a) (by omega)
  obtain ⟨v,n,hv⟩ := (entry g s).2 (by rw [p.flip z x];exact b) (by omega)
  have uV : u∈V := by
    rcases List.mem_cons.mp m with rfl|h
    · omega
    exact h
  have vV : v∈V := by
    rcases List.mem_cons.mp n with q|h
    · rw [q,p.flip z y] at hv;omega
    exact h
  have ux := List.mem_cons_of_mem x (List.mem_cons_of_mem y (List.mem_cons_of_mem z uV))
  have vx := List.mem_cons_of_mem x (List.mem_cons_of_mem y (List.mem_cons_of_mem z vV))
  have my : y∈x::y::z::V := by simp
  have mz : z∈x::y::z::V := by simp
  rw [p.flip y u] at hu
  rw [p.flip z v] at hv
  refine ⟨u,uV,v,vV,?_,?_,?_⟩
  · intro h
    rw [←h] at hv
    have := p.near u ux y my z mz hu
    omega
  · have t := Nat.mul_le_mul_left (2^k) (p.near u ux y my x List.mem_cons_self hu)
    rw [p.flip u x,p.flip y x,Nat.mul_left_comm (2^k) 2,a] at t
    exact t
  have t := Nat.mul_le_mul_left (2^k) (p.near v vx z mz x List.mem_cons_self hv)
  rw [p.flip v x,p.flip z x,Nat.mul_left_comm (2^k) 2,b] at t
  exact t

end Ternary.Waxwing
