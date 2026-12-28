import Ternary.BushlarkFork

/-! A uniform charge for two overlapping large projections. -/
namespace Ternary.Bushlark
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Wagtail Ibis Wattlebird

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {f : Fin d → Fin d}

theorem arm_ge2 (L : List (Box d)) (D : Distinct i j k)
    (p : 2≤Xij L j k) : 4≤Six (Wagtail.reserve L) i j k := by
  by_cases a : Xij L j k=3
  · exact arm3 L D a
  have u : Wagtail.reserve L j k i=2*(Xij L j k/2) := by
    simp [Wagtail.reserve,D.1,D.2.1,Wagtail.slice,a,rate]
  have v := reserve_rev L k j i
  unfold Six; omega

theorem fork_price (hd : 6≤d) (ev : d%2=0) (H : Hub L s o) (F : Routing L s f)
    (c : C L 2%2=1) (D : Distinct i j k)
    (u : 12≤Xij L j k+Sora.count L i j k) (v : 12≤Xij L i k+Sora.count L i j k)
    (w : 15≤Xij L i k+Xij L j k+Sora.count L i j k) :
    236+5*Six (clipped L s o) i j k ≤ 5*plane (room L s f)+
      5*Six (Wagtail.reserve L) i j k+24*Sora.count L i j k := by
  have r := parity_room hd ev H F c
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
  by_cases y : 9≤Sora.count L i j k
  · omega
  have n := e (by omega) (by omega)
  by_cases x : 8≤Sora.count L i j k
  · omega
  have := l (by omega) (by omega)
  have := multiple_room hd ev H F D.2.2
  omega

/-- Uniform extra charge when two large projections share an axis. -/
theorem fork_bound (hd : 6≤d) (ev : d%2=0) (h : Double L)
    (a : C L 0=0) (b : C L 1=3) (c : C L 2%2=1)
    (D : Distinct i j k)
    (u : 12≤Xij L j k+Sora.count L i j k) (v : 12≤Xij L i k+Sora.count L i j k)
    (w : 15≤Xij L i k+Xij L j k+Sora.count L i j k) :
    20*(d-1)*(2*d+1)+236 ≤ 10*(d+2)*C L 2 + 24*C L 3 := by
  obtain ⟨s,y,r⟩ := star h a b
  obtain ⟨o,H⟩ := getHub h a b y r
  obtain ⟨f,F⟩ := routing H
  have := front_account (by omega) H F D
  have := fork_price hd ev H F c D u v w
  omega

end Ternary.Bushlark
