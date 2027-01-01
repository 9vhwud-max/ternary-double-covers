import Ternary.LobeliaRatesHeavy

/-! Local price including the common shift. -/
namespace Ternary.LobeliaBid
open Cycle Lift
set_option maxHeartbeats 16890000
set_option maxRecDepth 16896

open Lower Chart Auk Eider Blackcap Cassowary
open Stiltfinch (sqGap sqGap_expand)
open LobeliaProfile
open LobeliaRates
def fund : Nat := 2500000

def firstRate (p m i j e : Nat) :=
  if p=1 then pale m (min i j) (max i j) e else 0

def nextRate (p m i j e : Nat) :=
  if p=2 then dark m (min i j) (max i j) e else 0

def entry (p m i j e h z : Nat) :=
  let a := firstRate p m i j e
  let b := nextRate p m i j e
  fund+127984*p+2*a*h+b*(4*z+3*h)-
    (271966*h+a+3*b+reserve i m j+reserve j m i)

theorem first_cap (p m i j e : Nat) : firstRate p m i j e ≤ 372828 := by
  unfold firstRate; split
  · exact pale_cap _ _ _ _
  · decide

theorem next_cap (p m i j e : Nat) : nextRate p m i j e ≤ 314044 := by
  unfold nextRate; split
  · exact dark_cap _ _ _ _
  · decide

end Ternary.LobeliaBid
