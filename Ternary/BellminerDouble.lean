import Ternary.BellminerSingle

/-! At least 244 units from two sharing a front. -/
namespace Ternary.Bellminer
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Wagtail Ibis Wattlebird Bushlark

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {f : Fin d → Fin d}

/-- Joint price with both incidences and the total number of lifts. -/
theorem two244 (hd : 6≤d) (ev : d%2=0) (h : Double L)
    (a : C L 0=0) (b₀ : C L 1=3) (c : 2*d+3≤C L 2) (e₀ : C L 2%2=1)
    (D : Distinct i j k)
    (u : 12≤Xij L j k+Sora.count L i j k) (v : 12≤Xij L i k+Sora.count L i j k)
    (w : 15≤Xij L i k+Xij L j k+Sora.count L i j k) :
    20*(d-1)*(2*d+1)+244 ≤ 10*(d+2)*C L 2 + 24*C L 3 := by
  obtain ⟨s,y,r₀⟩ := star h a b₀
  obtain ⟨o,H⟩ := getHub h a b₀ y r₀
  obtain ⟨f,F⟩ := routing H
  have l₀ := low_price hd ev H F c e₀ D
  have := front_account (by omega) H F D
  have r := parity_room hd ev H F e₀
  have t := cap24 H i j k
  by_cases a : 12≤Sora.count L i j k
  · by_cases b : 13≤Sora.count L i j k
    · omega
    by_cases e : 2≤Xij L j k
    · have := arm_ge2 L D e; omega
    have g := arm_ge2 L (i:=j) (j:=i) (k:=k) ⟨D.1.symm,D.2.2,D.2.1⟩ (by omega)
    rw [six12 _ j i] at g; omega
  have g := cap16 L s o (i:=i) (j:=j) (k:=k) (by omega) (by omega)
  by_cases b : 11≤Sora.count L i j k
  · omega
  obtain ⟨z,e,l⟩ := two_reserves L D (by omega) (by omega)
  by_cases y₁ : 9≤Sora.count L i j k
  · by_cases l₁ : Six (Wagtail.reserve L) i j k<12
    · have := l₀ l₁; omega
    omega
  have n := e (by omega) (by omega)
  by_cases x : 8≤Sora.count L i j k
  · omega
  have := l (by omega) (by omega)
  have := multiple_room hd ev H F D.2.2
  omega

end Ternary.Bellminer
