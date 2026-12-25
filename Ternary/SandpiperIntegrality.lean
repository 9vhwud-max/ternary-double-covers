import Ternary.SandpiperStrong

/-! The last two low projections of a depth-103 seven-cover. -/
namespace Ternary.Sandpiper
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin

set_option maxHeartbeats 3500000 in
theorem conflict {a b c t e u : Nat}
    (g : 321*a+258*b+196*c+136*t+80*e+32*u=10966)
    (base : 6 ≤ 3*a+2*b)
    (pairs : 126 ≤ 21*a+18*b+6*c)
    (n : 2268≤126*a+120*b+86*c+36*t)
    (r : 6890≤1047*a+558*b+244*c+72*t)
    (p : 10374≤357*a+330*b+252*c+152*t+64*e)
    (v : 46074≤903*a+846*b+732*c+568*t+368*e+160*u)
    (h : 280182≤8001*a+7362*b+5764*c+3720*t+1872*e+480*u) : False := by
  have g₁ : 1047*a+558*b+244*c+72*t≤7138 := by omega
  have g₂ : 11556*a+5832*b+2384*c+672*t≤68184 := by omega
  have d : 702*a+444*b+248*c+112*t+32*e≤8756 := by omega
  have t₁ : (a+2*b+4*c+8*t)%16=6 := by omega
  have low : a=0 ∧ b=3 := by
    clear p v h d g
    have z : a=0 := by omega
    subst a
    have z : b=3 ∨ b=5 := by omega
    rcases z with z|z
    · omega
    · have k : c=7 := by omega
      omega
  obtain ⟨rfl,rfl⟩ := low
  have cases : (c=12 ∧ t=32) ∨ (c=14 ∧ t=25) := by
    clear p v h d g
    have z : c=12 ∨ c=14 ∨ c=16 ∨ c=18 := by omega
    rcases z with q|q|q|q <;> omega
  rcases cases with ⟨x,y⟩|⟨x,y⟩ <;> omega

end Ternary.Sandpiper
