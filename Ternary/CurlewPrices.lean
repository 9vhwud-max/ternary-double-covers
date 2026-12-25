import Ternary.CurlewShape

/-! Low fees at the line centres and residual pair capacities. -/
namespace Ternary.Curlew
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Stilt
variable {B : List (Box 5)}
variable {b c j p K : Nat} {x y z : Z → Nat} {u v w : Z}

theorem third (f : Sheet 5 c 3 p K x y z) (e : 8*K+4*c≤104) : p=K := by
  obtain ⟨v,w,u,wv,uv,wu,t,r⟩ := f.one (by decide) (by omega)
  have a := f.j3 w; have b := f.j3 u
  have q : sum3 z+3*p=c+2*K := f.zs
  rw [perm3 _ wv uv wu] at q
  have := f.cap v; have := f.room
  unfold basic at t r; omega

theorem second (f : Sheet 5 c 2 p K x y z) (m : c=10 ∨ c=12) :
    28≤2*K+c := by
  have := f.low (by decide)
  by_cases t : 28≤2*K+c
  · exact t
  have := f.at_two (by omega)
  omega

theorem fifth (f : Sheet 5 c 5 p K x y z) (m : c=10 ∨ c=12) :
    22≤2*K+c := by
  have := f.low (by decide)
  have := f.room
  by_cases t : 22≤2*K+c
  · exact t
  have := f.at_five (by omega)
  omega

theorem fifth_far (f : Sheet 5 10 5 p K x y z) (h : p≤2) : 10≤K := by
  have a (v) : 8≤z v ∧ (p≤1 → x v=2 → 11≤z v) ∧ x v≤2+2*y v := by
    have := f.cap v; have := f.j5 v; have := (f.get v).par
    have := (f.get v).narrow; omega
  have := f.zs; have := f.xs; have := f.ys
  have := a 0; have := a 1; have := a 2; omega

theorem third_step (f : Sheet 5 c 3 p K x y z) (m : c=10 ∨ c=12) :
    26≤2*K+c ∧ (2*K+c=26 → p=K) := by
  have := f.low (by decide)
  have := f.room
  refine ⟨?_,fun e => third f (by omega)⟩
  by_cases t : 26≤2*K+c
  · exact t
  have := f.at_three (by omega)
  omega

theorem third_far (f : Sheet 5 10 3 p K x y z) (h : p≤3) : 10≤K := by
  have a (v) : 58≤Stilt.mark x y z v := by
    have := f.cap v
    have := f.j3 v
    have t := f.bounds (by decide) v
    unfold basic at t; omega
  have := a 0; have := a 1; have := a 2
  have r := f.total; unfold sum3 at r; omega

end Ternary.Curlew
