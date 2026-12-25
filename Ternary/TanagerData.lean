import Ternary.TanagerLines

/-! A common integer coordinate for two lifted prices. -/
namespace Ternary.Tanager
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {a b c t j : Nat}

/-- Put j = 5t + 2 x₄. The two lifted prices have slopes 96 and
    32 in j. In particular their lower bounds on j increase with t. -/
structure Data (a b c t j : Nat) : Prop where
  ab : (a+2*b+4*c)%8=6
  low : (a+2*b+4*c+8*t)%16=6
  high : (a+2*b+4*c+8*j)%32=22
  far : 2268≤126*a+120*b+86*c+36*t
  extra : 4158≤231*a+198*b+148*c+72*t
  old : 10374+8*t≤357*a+330*b+252*c+32*j
  strong : 29862+24*t≤945*a+834*b+676*c+96*j

def Paid (a b c t j : Nat) : Prop :=
  8370≤331*a+278*b+204*c+24*j ∧
  16506≤999*a+814*b+492*c+96*t+24*j ∧
  (a=0 → 2758≤105*a+82*b+68*c+8*j+16*(b-5)) ∧
  (a=2 → 2790≤105*a+82*b+68*c+8*j+16*b)

theorem Data.safe (D : Data a b c t j)
    (v : 6696≤906*a+636*b+272*c)
    (w : 37800≤5226*a+3900*b+1360*c)
    (x : a=0 → 5544≤252*b+272*c+576*(b-5))
    (y : a=2 → 6696≤1428+828*b+272*c) : Paid a b c t j := by
  have := D.strong
  have := D.extra
  unfold Paid
  refine ⟨by omega,by omega,fun e => ?_,fun e => ?_⟩
  · have := x e; omega
  · have := y e; omega

end Ternary.Tanager
