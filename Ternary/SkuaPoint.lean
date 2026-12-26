import Ternary.SkuaConvex

/-! Spending the light deficit and the heavy reserve at one window. -/
namespace Ternary.Skua
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
open Heron Pine

theorem light_price {u y a t : Nat} (h : y≤2*t) :
    (2*a+1)*y+a*(2*u-2*y) ≤ (a+1)*u*2+((2*a+1)*t-(a+1)*u)*2 := by
  by_cases e : y ≤ u
  · have hg := congrArg (fun k => a*k) (show 2*u-2*y+2*y=2*u by omega)
    grind
  rw [show 2*u-2*y = 0 by omega,Nat.mul_zero,Nat.add_zero]
  have h1 := Nat.mul_le_mul_left (2*a+1) h
  have h2 : (2*a+1)*t ≤ (a+1)*u+((2*a+1)*t-(a+1)*u) := by omega
  grind

theorem pay_light (h : Double L) (a : Nat) (J : List (Fin d)) (v : Window d) :
    (2*a+1)*useAt L J v+a*(weak L J v+(4*J.length)*storm L v) ≤
      ((a+1)*J.length)*countAt L v + profit a L J v * countAt L v + a*spent L J v := by
  have he : countAt L v%2=0 := even_units h v
  by_cases hl : countAt L v=2
  · have hp : total J (live L v) ≤ spread L J v :=
      total_le _ _ _ (fun i _ => endpoint_distinct h hl i)
    have hs : useAt L J v ≤ 2*spread L J v := Nat.mul_le_mul_left _ hp
    simpa [weak,gap,storm,spent,profit,lit,excess,hl] using
      light_price (u:=J.length) (a:=a) hs
  by_cases hn : countAt L v=0
  · have ht := ceiling_count h J v
    simp only [hn,Nat.mul_zero,Nat.le_zero] at ht
    simp [hn,ht,weak,gap,storm,spent]
  have hx : 4 ≤ countAt L v := by omega
  have ht := Nat.mul_le_mul_left ((a+1)*J.length) hx
  have hh := ceiling L J v
  simp only [weak,gap,storm,spent,hx,ite_true,hl,ite_false,Nat.mul_one,Nat.zero_add]
  grind

theorem storm_cap (P Q : Nat) (L : List (Box d)) (I : List (Fin d)) (c : Window d) :
    4*panel P Q I c (storm L) ≤ panel P Q I c (countAt L) := by
  rw [←panel_mul]
  apply panel_le
  intro v _
  unfold storm
  split <;> omega

end Ternary.Skua
