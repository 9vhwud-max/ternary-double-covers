import Ternary.EgretReserve

/-! Every edge in a minimal five-dimensional matching is visible at all three letters. -/
namespace Ternary.Egret
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel Petrel
open Zinc (Keeps)
open Spruce (tri)
variable {B : List (Box 5)} {A : List (Box 6)} {r s i j a b k l : Fin 6} {v w u : Z}
/-- A minimum on the first three ranks, with one specified line axis. -/
structure Light (B : List (Box 5)) (h : Fin 5) : Prop where
  cov : Double B
  zero : C B 0=0
  three : Xi B h=3
  off : ∀ j, j≠h → Xi B j=0
  net : ∃ f, Matching B h f

variable {c x y z : Fin 5}
theorem light (h : Double B) (a : C B 0=0) (b : C B 1=3)
    (k : C B 2=8) (p : Xi B c=3) : Light B c := by
  obtain ⟨d,hd,off,f,t⟩ := matching h a b k
  by_cases r : c=d
  · subst c; exact ⟨h,a,hd,off,f,t⟩
  have := off c r; omega

theorem Light.zero_edge (H : Light B c) (x) : Xij B c x=0 := by
  obtain ⟨f,_,_,e⟩ := H.net
  simp [e]

theorem Light.mate (H : Light B c) (hc : x≠c) :
    ∃ y, y≠x ∧ y≠c ∧ Xij B x y=4 ∧ (∀ z, z≠y → Xij B x z=0) := by
  obtain ⟨f,ff,fix,e⟩ := H.net
  refine ⟨f x,fun g => hc ((fix x).mp g),?_,by simp [e,hc],?_⟩
  · intro h
    have t := ff x
    rw [h,(fix c).mpr rfl] at t
    exact hc t.symm
  · intro z ne; simp [e,ne]

theorem Light.active (H : Light B c) (p : 0<Xij B x y) :
    x≠c ∧ y≠c ∧ Xij B x y=4 ∧ ∀ z, z≠y → Xij B x z=0 := by
  have nc : x≠c := by rintro rfl; rw [H.zero_edge] at p; omega
  obtain ⟨u,_,u0,f,h⟩ := H.mate nc
  by_cases a : y=u
  · subst y; exact ⟨nc,u0,f,h⟩
  have := h y a; omega

theorem Light.lit (H : Light B c) (xy : x≠y) (p : 0<Xij B x y) (v : Z) :
    0<Y B x y v := by
  obtain ⟨xc,yc,f,h⟩ := H.active p
  have yx := H.off x xc
  have y0 := H.off y yc
  have ag := Y_sum B x y xy
  have cg := Y_sum B x c xc
  rw [f,y0] at ag
  rw [H.three,h c yc.symm] at cg
  have u (w : Z) : Y B x y w≤4 ∧ (Y B x y w=4 → 3≤Y B x c w) := by
    have b := Y_cap B x y xy w
    refine ⟨by omega, fun t => ?_⟩
    have k : sources B x w=0 := by
      have := sum3ge (sources B x) w
      rw [source_sum,H.zero,yx] at this
      omega
    have odd := zero_odd H.cov k
    unfold Myrtle.first at odd
    have vv (j) (jc : j≠c) (jy : j≠y) : Y B x j w=0 := by
      by_cases g : x=j
      · subst j; exact y_self _ _ _
      have := Y_cap B x j g w
      rw [H.off j jc,h j jy] at this
      omega
    rw [two_terms yc.symm vv,t] at odd
    have := Y_ne_one H.cov H.zero x yx c w
    omega
  obtain ⟨r,s,a,b,d⟩ := other v
  rw [perm3 _ a b d] at ag cg
  have := u r
  have := u s
  omega

end Ternary.Egret
