import Ternary.EgretFrame

/-! An edge in a tight child forces an entire column in the transverse cut. -/
namespace Ternary.Egret
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel Petrel
open Zinc (Keeps)
open Spruce (tri)
variable {B : List (Box 5)} {A : List (Box 6)} {r s i j a b k l : Fin 6} {v w u : Z}
def Post (A : List (Box 6)) (i j : Fin 6) (v : Z) :=
  Light (restrictList A i v) (drop i j)

theorem post_of (F : Fork A r s) (z : Xi A i=0) (ij : i≠j)
    (h : Y A i j v=3) (b : Myrtle.first A i v=3) (c : C (restrictList A i v) 2=8) :
    Post A i j v := by
  have a := F.source z v
  rw [Harrier.src] at a
  exact light (restrict_double F.double i v) a ((sumY A i v).symm.trans b) c
    ((line A ij v).trans h)

theorem Post.clear (p : Post A i j v) (k) : edge A i j k v=0 :=
  Light.zero_edge p _

theorem Post.link (p : Post A i j v) (ia : i≠a) (ib : i≠b) (ab : a≠b)
    (t : 0<edge A i a b v) (z : Xij A a b=0) (w : Z) :
    0<edge A a i b w := by
  have m := Light.lit p (apart ia ib ab) t w
  have n := Light.off p _ (Light.active p t).2.1
  rw [line A ib] at n
  have := pass A ia ib ab v w
  omega

theorem Post.other (p : Post A i j v) (ib : i≠b) (ik : i≠k) (kb : k≠b)
    (h : 0<edge A i a b v) : edge A i a k v=0 :=
  (Light.active p h).2.2.2 _ (apart ik ib kb)

private theorem covered {x y z u v : Fin 5}
    (xy : x≠y) (xz : x≠z) (xu : x≠u) (xv : x≠v) (yz : y≠z)
    (yu : y≠u) (yv : y≠v) (zu : z≠u) (zv : z≠v) (uv : u≠v)
    (t : Fin 5) : t=x ∨ t=y ∨ t=z ∨ t=u ∨ t=v := by
  have f (w : Fin 5) : (if w=x then 1 else 0)+(if w=y then 1 else 0)+
      (if w=z then 1 else 0)+(if w=u then 1 else 0)+(if w=v then 1 else 0) ≤ 1 := by grind
  have := each_eq f (by simp only [sumI_add,sumI_delta,sumOne]; decide) t
  grind

theorem Post.pick (p : Post A i j v) (f : Frame r s i j a b) :
    edge A i a r v=4 ∨ edge A i a s v=4 ∨ edge A i a b v=4 := by
  have ij := f.ij; have ir := f.ri.symm; have si := f.si.symm
  have ia := f.ia; have ib := f.ib
  obtain ⟨t,x,y,h,_⟩ := Light.mate p (apart ij ia f.ja).symm
  have u := covered (apart ij ia f.ja) (apart ij ir f.rj.symm)
    (apart ij si f.sj.symm) (apart ij ib f.jb) (apart ia ir f.ra.symm)
    (apart ia si f.sa.symm) (apart ia ib f.ab) (apart ir si f.rs)
    (apart ir ib f.rb) (apart si ib f.sb) t
  unfold edge
  rcases u with e|e|e|e|e
  · exact (y e).elim
  · exact (x e).elim
  · exact .inl (e ▸ h)
  · exact .inr (.inl (e ▸ h))
  · exact .inr (.inr (e ▸ h))

theorem Frame.five (f : Frame r s i j a b) (t : Fin 5) :
    t=drop i j ∨ t=drop i a ∨ t=drop i r ∨ t=drop i s ∨ t=drop i b := by
  have ij := f.ij; have ir := f.ri.symm; have si := f.si.symm
  have ia := f.ia; have ib := f.ib
  exact covered (apart ij ia f.ja) (apart ij ir f.rj.symm)
    (apart ij si f.sj.symm) (apart ij ib f.jb) (apart ia ir f.ra.symm)
    (apart ia si f.sa.symm) (apart ia ib f.ab) (apart ir si f.rs)
    (apart ir ib f.rb) (apart si ib f.sb) t

end Ternary.Egret
