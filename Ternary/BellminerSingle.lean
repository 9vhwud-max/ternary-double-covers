import Ternary.BellminerSplit

/-! At least 192 units from one heavy projection. -/
namespace Ternary.Bellminer
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Wagtail Ibis Wattlebird Bushlark

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {f : Fin d → Fin d}

theorem low_price (hd : 6≤d) (ev : d%2=0) (H : Hub L s o) (F : Routing L s f)
    (c : 2*d+3≤C L 2) (e : C L 2%2=1) (D : Distinct i j k)
    (l : Six (Wagtail.reserve L) i j k<12) :
    20*(d-1)*(2*d+1)+80+5*Six (Wagtail.reserve L) i j k+24*Sora.count L i j k ≤
      10*(d+2)*C L 2 + 24*C L 3+5*Six (clipped L s o) i j k := by
  have p := part6 L s o D false
  rw [part,ite_eq_left (by simp [show ¬12≤Six (Wagtail.reserve L) i j k by omega]),rebate] at p
  have z : size3 L i j k=Sora.count L i j k := ite_eq_left D
  have := below L s o i j k
  have := spent hd ev H F c e
  have := split_sum L s o
  have := audited (by omega) H F
  omega

/-- Every large projection adds 192 to the basic estimate. -/
theorem one192 (hd : 6≤d) (ev : d%2=0) (h : Double L)
    (a : C L 0=0) (b : C L 1=3) (c : 2*d+3≤C L 2) (e : C L 2%2=1)
    (D : Distinct i j k) (u : 12≤Xij L j k+Sora.count L i j k) :
    20*(d-1)*(2*d+1)+192 ≤ 10*(d+2)*C L 2 + 24*C L 3 := by
  obtain ⟨s,y,r⟩ := star h a b
  obtain ⟨o,H⟩ := getHub h a b y r
  obtain ⟨f,F⟩ := routing H
  by_cases p : 5≤Xij L j k
  · have := high_multiple H F hd ev D p u
    have := sharpen (by omega) H F
    omega
  have := cap24 H i j k
  have := parity_room hd ev H F e
  have := front_account (by omega) H F D
  by_cases l : Six (Wagtail.reserve L) i j k<12
  · have t := low_price hd ev H F c e D l
    by_cases z : Xij L j k=4
    · have := rate_pair L D z; omega
    by_cases w : Xij L j k=3
    · have := arm3 L D w; omega
    omega
  omega

end Ternary.Bellminer
