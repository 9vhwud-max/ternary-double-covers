import Ternary.WaxwingNear

/-! Two small external overlaps would violate the four-entry slack. -/
namespace Ternary.Waxwing
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A B P : List (Box d)} {a b c : Box d}
variable {α : Type} {T k : Nat} {U V : List α} {r : α → α → Nat} {x y z : α}

theorem four {u v : α} (p : Frame T r (x::y::z::u::v::V))
    (s : V.length+3=k) :
    8*T≤2^k*(r x y+r x z+r x u+r x v) := by
  have e := p.row x _ (List.Perm.refl _)
  simp only [total_cons] at e
  have a := positive p.size (p.unit x List.mem_cons_self y (by simp))
  have b (w) (m : w∈V) : Dyadic T (r x w) :=
    p.unit _ List.mem_cons_self _ (by simp [m])
  have t := (slack rfl p.size b (by omega)).1
  have l := congrArg (fun w => 2^V.length*w) e
  rw [←s,Nat.pow_add,show (2:Nat)^3=8 by decide,Nat.mul_right_comm]
  simp only [Nat.mul_add] at l ⊢
  omega

theorem forbid (p : Frame T r (x::y::z::V)) (s : V.length+1=k)
    (l : 4≤k) (a : 2^k*r x y=T) (b : 2^k*r x z=T)
    (c : 2^k*r y z≤2*T) : False := by
  obtain ⟨u,m,v,n,j,f,g⟩ := two_neighbours p s l a b c
  have e := List.perm_cons_erase m
  have q : v∈V.erase u := (List.mem_cons.mp (e.mem_iff.mp n)).resolve_left (Ne.symm j)
  have h := e.trans (List.Perm.cons u (List.perm_cons_erase q))
  have x0 := h.length_eq
  rw [List.length_cons,List.length_cons] at x0
  have d := four (permute p (List.Perm.cons x (List.Perm.cons y (List.Perm.cons z h))))
    (k:=k) (by omega)
  simp only [Nat.mul_add] at d
  have := p.size
  omega

end Ternary.Waxwing
