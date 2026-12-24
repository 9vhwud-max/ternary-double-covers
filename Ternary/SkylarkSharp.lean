import Ternary.SkylarkShift

/-! A sharp price in dimension five obtained by lifting the exceptional point branch. -/
namespace Ternary.Skylark
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096


open Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch

def tariff (a b c t : Nat) := 111*a+110*b+60*c+24*t

theorem point_price {L : List (Box 5)} (h : Double L) (a : C L 0=2) (b : C L 1=0) :
    81 ≤ 5*C L 2 + 2*C L 3 := by
  have r := vol5 h
  have u := (two_points (by decide) h a b).1
  have p := Hazel.pair_price (by decide) h
  by_cases z : C L 2=11
  · have := five h a b z; omega
  omega

theorem front {L : List (Box 5)} (h : Double L) :
    1194 ≤ tariff (C L 0) (C L 1) (C L 2) (C L 3) := by
  have p := Avocet.price h
  unfold Avocet.low at p
  unfold tariff
  by_cases e : 6 ≤ C L 0 + 2*C L 1
  · omega
  have r := vol5 h
  have u := Hazel.base_price h
  have a : C L 0=2 := by omega
  have b : C L 1=0 := by omega
  have := point_price h a b
  omega

def bill (k : Nat) := [111,110,60,24,0,0].getD k 0

def frontQuote : Quote 5 :=
  ⟨bill,1194,fun L h => by
    rw [sum5]
    change 1194 ≤ 111*C L 0 + 110*C L 1 + 60*C L 2 + 24*C L 3 + 0*C L 4 + 0*C L 5
    simpa [tariff] using front h⟩

theorem sharp :
    ∃ L : List (Box 5), Double L ∧ L.length=43 ∧
        tariff (C L 0) (C L 1) (C L 2) (C L 3)=1194 := by
  refine ⟨Linnet.sample, Linnet.sample_double, Linnet.sample_ranks.1, ?_⟩
  obtain ⟨_,a,b,c,t,_⟩ := Linnet.sample_ranks
  rw [a,b,c,t]
  decide +kernel

theorem separation :
    Avocet.low 2 0 11 11 = 1122 ∧ Linnet.low 2 0 11 11 = 390 ∧
    low 2 0 11 11 = 250 ∧ tariff 2 0 11 11 = 1146 ∧ 1146 < 1194 := by decide +kernel

end Ternary.Skylark
