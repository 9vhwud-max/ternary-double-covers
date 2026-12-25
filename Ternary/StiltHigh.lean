import Ternary.StiltRungs

/-! Higher-degree rows and small pair capacities. -/
namespace Ternary.Stilt
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora
variable {B : List (Box 5)}
variable {b c j p K : Nat} {x y z : Z → Nat} {u v w : Z}

theorem Tile.narrow {r s t : Nat} (h : Tile r s t) (a : r≤4) (b : s≤2) :
    8≤t ∧ (r≤2 → s≤1 → 11≤t) := by
  have := h.par
  have := h.zero; have := h.two; have := h.four
  omega

theorem Sheet.near (f : Sheet b c j p K x y z)
    (e : 8*(j+K)+6*b+4*c≤134) (v : Z) :
    (6≤x v ∧ 42≤mark x y z v) ∨
      (x v≤4 ∧ 50≤mark x y z v ∧ basic (x v) (y v) (z v)) := by
  by_cases a : 6≤x v
  · exact .inl ⟨a,(f.get v).all⟩
  have t := (f.get v).low (by omega)
  have q := f.total
  obtain ⟨w,u,h,g,r⟩ := other v
  rw [perm3 _ h g r] at q
  have m : 42≤mark x y z w := (f.get w).all
  have n : 42≤mark x y z u := (f.get u).all
  have s := (f.get v).even
  unfold mark at *
  rcases t with ⟨p,g⟩|t
  · exact .inr ⟨by omega,by omega,g⟩
  omega

theorem Sheet.broad (f : Sheet b c j p K x y z)
    (a : j≤7) (s : b+p<6+j) (t : c+K<8+2*p) : 134<8*(j+K)+6*b+4*c := by
  by_cases e : 8*(j+K)+6*b+4*c≤134
  · have r (v) : (6≤x v ∧ 42≤mark x y z v) ∨ (x v=4 ∧ 50≤mark x y z v) := by
      have h := f.near e v
      have := f.cap v
      unfold basic at h; omega
    have := r 0; have := r 1; have := r 2; have := f.xs
    have q := f.total; unfold sum3 at q; omega
  omega

theorem Sheet.three_cost (f : Sheet 9 0 3 p K x y z) : 11≤K := by
  have r := f.room
  by_cases e : 11≤K
  · exact e
  obtain ⟨v,w,u,wv,uv,wu,m,n⟩ := f.one (by decide) (by omega)
  have q : sum3 y+3=9+2*p := f.ys
  rw [perm3 _ wv uv wu] at q
  have := f.j3 w; have := f.j3 u
  unfold basic at m n
  omega

theorem Sheet.six_cost (f : Sheet 9 0 6 p K x y z) : 8≤K := by
  have r := f.room
  by_cases e : 8≤K
  · exact e
  have a (v) : 6≤x v ∨ (3≤y v ∧ 4≤x v) := by
    have h := f.get v
    have := f.cap v
    have := h.narrow; have := h.zero
    have := h.even
    have := h.par
    omega
  have := a 0; have := a 1; have := a 2; have := f.xs; have := f.ys; omega

end Ternary.Stilt
