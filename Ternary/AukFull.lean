import Ternary.AukColor

/-! Live lines and equal colours supply the pinning hypotheses. -/
namespace Ternary.Auk
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
open Heron Pine


variable {i j k : Fin d} {x y z : Ink}

theorem full_base (h : Double L) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (hp : Book (half L c i j k))
    (hi : axis c i=some x) (hj : axis c j=some y) (hk : axis c k=some z)
    (li : live L c i=1) (lj : live L c j=1) (lk : live L c k=1) :
    (∀ a, half L c i j k a y z=1) ∧ (∀ b, half L c i j k x b z=1) ∧
    (∀ t, half L c i j k x y t=1) := by
  have ht (a b t : Ink) : half L c i j k a b t ≤ 1 := (hp.top t).bit a b
  have q := home hi hj hk
  refine ⟨?_,?_,?_⟩
  · intro a
    have e := whole h li a
    rw [←q,tile_i,actual h] at e
    have := ht a y z; omega
  · intro b
    have e := whole h lj b
    rw [←q,tile_j ij,actual h] at e
    have := ht x b z; omega
  intro t
  have e := whole h lk t
  rw [←q,tile_k ik jk,actual h] at e
  have := ht x y t; omega

theorem gaps (h : Double L) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (hp : Book (half L c i j k))
    (hi : axis c i=some x) (hj : axis c j=some y) (hk : axis c k=some z)
    (fi : ∀ a, half L c i j k a y z=1) (fj : ∀ b, half L c i j k x b z=1)
    (fk : ∀ t, half L c i j k x y t=1)
    (e : colour L c i k=colour L c j k) :
    ∃ t a b, half L c i j k a y t=0 ∧ half L c i j k x b t=0 := by
  have q := home hi hj hk
  have gi : ∃ t, Gap L c i k t := by
    obtain ⟨t,ne,a,ha⟩ := hp.has_gap fi fk
    refine ⟨t,by rw [hk]; exact fun r => ne (Option.some.inj r),a,?_⟩
    rw [←q,tile_k ik jk,tile_i,actual h,ha,Nat.mul_zero]
  have gj : ∃ t, Gap L c j k t := by
    have ex : area (pageX (half L c i j k) x)=8 :=
      (hp.side x).full_corner (x:=y) (y:=z)
        (by simp [horiz,pageX,sum3,fk]) (by simp [vert,pageX,sum3,fj])
    obtain ⟨t,b,hb⟩ := (hp.side x).vacant ex
    change half L c i j k x b t=0 at hb
    refine ⟨t,?_,b,?_⟩
    · rw [hk]; intro r
      have := Option.some.inj r; subst t; have := fj b; omega
    rw [←q,tile_k ik jk,tile_j ij,actual h,hb,Nat.mul_zero]
  obtain ⟨t,⟨_,a,ha⟩,⟨_,b,hb⟩⟩ := coloured hk gi gj e
  rw [←q,tile_k ik jk,tile_i,actual h] at ha
  rw [←q,tile_k ik jk,tile_j ij,actual h] at hb
  exact ⟨t,a,b,by omega⟩

end Ternary.Auk
