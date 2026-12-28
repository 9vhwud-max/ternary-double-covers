import Ternary.LaughingthrushBest

/-! Three lower prices on the same 135 sections. -/
namespace Ternary.Rockfowl
open Lower Chart
set_option maxHeartbeats 2580000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Hillstar
variable {A U : List (Box 6)}

theorem bill6 (h : Mixed A U) :
    318735 ≤ 3555*C A 0+4800*C A 1+5916*C A 2+6480*C A 3+6048*C A 4+4320*C A 5 +
      (5355*C U 0+6130*C U 1+6520*C U 2+6060*C U 3+3984*C U 4) := by
  have y := mix_lo h (fun B => 1185*C B 0+1446*C B 1+1512*C B 2+1296*C B 3+864*C B 4)
    (fun B => 1785*C B 0+1738*C B 1+1522*C B 2+996*C B 3) 35415 (fun _ _ h' => Frigatebird.bill5 h')
  simp only [Hazel.cut_add,Hazel.cut_mul,count,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul] at y
  omega

theorem short6 (h : Mixed A U) :
    1620 ≤ 30*C A 0+40*C A 1+46*C A 2+42*C A 3+24*C A 4 +
      (60*C U 0+60*C U 1+48*C U 2+24*C U 3) := by
  have y := mix_lo h (fun B => 10*C B 0+12*C B 1+11*C B 2+6*C B 3)
    (fun B => 20*C B 0+16*C B 1+8*C B 2) 180 (fun _ _ h' => Brambling.short5 h')
  simp only [Hazel.cut_add,Hazel.cut_mul,count,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul] at y
  omega

theorem deep6 (h : Mixed A U) :
    810 ≤ 45*C A 0+50*C A 1+44*C A 2+24*C A 3 +
      (90*C U 0+60*C U 1+24*C U 2) := by
  have y := mix_lo h (fun B => 15*C B 0+14*C B 1+8*C B 2)
    (fun B => 30*C B 0+12*C B 1) 90 (fun _ _ h' => Brambling.tri5 h')
  simp only [Hazel.cut_add,Hazel.cut_mul,count,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul] at y
  omega

end Ternary.Rockfowl
