import Ternary.FrigatebirdArithmetic

/-! A four-axis price combining all nine boundary eliminations. -/
namespace Ternary.Frigatebird
open Lower Chart
set_option maxHeartbeats 2560000
set_option maxRecDepth 4096

open Joint hiding row D
open DawnMix Hillstar Woodhen
variable {A U : List (Box 4)}

theorem bill4 (h : Mixed A U) :
    2361≤237*C A 0+243*C A 1+180*C A 2+108*C A 3+
      (357*C U 0+256*C U 1+166*C U 2) := by
  have j := Brambling.third_price h
  have l := Woodhen.price4 h
  have y := triangle h
  have z := congruence h
  by_cases a : C A 0=0
  case neg => omega
  have f := no_single h a
  by_cases g : 177≤59*C A 1+61*C U 0
  · omega
  have k : C A 1=0 ∧ C U 0=1 := by omega
  have p : Root A U := ⟨a,k.1,k.2⟩
  have m := mass4 h
  have u := arith (C A 2) (C A 3) (C U 1) (C U 2) (C A 4+C U 3+2*C U 4)
    (by omega) (by omega) (by omega)
    (fun c v => Takahe.balance h ⟨a,k.1,c,k.2,v⟩)
    (Waxbill.no_square h (by omega))
    (fun c t v w => two h p c t v w)
    (fun c t v w => three h p c t v w)
    (fun c t v w => four h p c t v w)
    (fun c v => eight h p c v)
    (fun v => total_price h p v)
  omega

end Ternary.Frigatebird
