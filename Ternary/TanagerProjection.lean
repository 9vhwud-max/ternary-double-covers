import Ternary.TanagerSections

/-! Eliminate the sixth rank at depth at most 318. -/
namespace Ternary.Tanager
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin
open Hazel (sumCuts cut_add cut_mul cut_ge mod32)
variable {A : List (Box 6)} {L : List (Box 7)} {M : List (Box 8)}

structure Limit (a b c t e u : Nat) : Prop where
  mod64 : (a+2*b+4*c+8*t+16*e+32*u)%64=2
  floor : 5166≤627*a+462*b+188*c+24*t
  rent : 14430≤3449*a+1410*b+424*c+96*t
  step : 5040≤312*a+232*b+160*c+72*t
  left : 200880≤2648*a+2608*b+2336*c+1824*t+1152*e+480*u
  right : 396144≤7992*a+7696*b+6208*c+4032*t+1920*e+480*u
  ceil : 1151*a+734*b+444*c+248*t+112*e+32*u≤26046

theorem limit (h : Double M) (p : dep M≤318) :
    Limit (C M 0) (C M 1) (C M 2) (C M 3) (C M 4) (C M 5) := by
  have r := extra8 h
  have q := (cut8 h).1
  have n := Hazel.base_price h
  have g := g8 h
  refine ⟨?_,r,by omega,low8 h,rise8 h,crest8 h,?_⟩
  · have t : C M 0+2*C M 1+4*C M 2+8*C M 3+16*C M 4+32*C M 5+
        64*(12*C M 0+10*C M 1+8*C M 2+6*C M 3+4*C M 4+2*C M 5+C M 6)
        =2+64*(205+2*dep M) := by omega
    omega
  have := top8 h; omega

end Ternary.Tanager
