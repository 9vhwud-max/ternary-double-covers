import Ternary.CurlewThaw

/-! A high-incidence centre pushes every ray two steps above the minimum. -/
namespace Ternary.Curlew
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel Petrel
open Egret Stilt
open Zinc (Keeps)
open Spruce (tri)
variable {B : List (Box 5)} {A : List (Box 6)} {r s i j a b k l : Fin 6} {v w u : Z}
theorem Lock.large (F : Lock A s) (d : 6≤spoke A s) (t : i≠s)
    (x : Xij A s i=2) : 12≤dues A i := by
  by_cases p : 12≤dues A i
  · exact p
  have l := F.off i t
  have P := F.base.pins l (by have := F.ray t; omega)
  have f := F.base.cut i; rw [l] at f
  obtain ⟨v,w,u,h,k,m,a,b⟩ := f.one (by decide) (by omega)
  have q (r) (g : basic (dots A i r) (col A i r) (rows A i r)) :
      Post A i s r ∧ rows A i r=8 := by
    have e : rows A i r=8 := by
      have := (f.cap r).1; unfold basic at g; omega
    exact ⟨P.post t (P.all t (by rw [Xij_symm,x,F.root]) r) e,e⟩
  have e : sum3 (rows A i)+3*spoke A i=10+2*dues A i := f.zs
  rw [perm3 _ h k m,(q _ a).2,(q _ b).2] at e
  have := F.ray t
  have := F.frozen t x P h k m (q _ a).1 (q _ b).1 (by omega)
  omega

end Ternary.Curlew
