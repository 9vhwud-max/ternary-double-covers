import Ternary.StiltfinchRates

/-! A nonnegative local price with the full transfer identity. -/
namespace Ternary.Stiltfinch
open Lower Chart
set_option maxHeartbeats 6250000
set_option maxRecDepth 6256

open Auk Eider Blackcap Cassowary


def fund : Nat := 3000000

def firstRate (p m i j e : Nat) :=
  if p=1 then pale m (min i j) (max i j) e else 0

def nextRate (p m i j e : Nat) :=
  if p=2 then dark m (min i j) (max i j) e else 0

def entry (p m i j e h z : Nat) :=
  let a := firstRate p m i j e
  let b := nextRate p m i j e
  fund+176400*p+2*a*h+b*(4*z+3*h)-
    (371700*h+a+3*b+reserve i m+reserve j m)

theorem first_cap (p m i j e : Nat) : firstRate p m i j e ≤ 424528 := by
  unfold firstRate; split
  · exact pale_cap _ _ _ _
  · decide

theorem next_cap (p m i j e : Nat) : nextRate p m i j e ≤ 493300 := by
  unfold nextRate; split
  · exact dark_cap _ _ _ _
  · decide

theorem unshift (p m i j e h z : Nat) (hh : h≤1) :
    entry p m i j e h z + (371700*h+firstRate p m i j e+3*nextRate p m i j e+
      reserve i m+reserve j m) =
    fund+176400*p+2*firstRate p m i j e*h+nextRate p m i j e*(4*z+3*h) := by
  have := first_cap p m i j e
  have := next_cap p m i j e
  have := reserve_cap i m
  have := reserve_cap j m
  apply Nat.sub_add_cancel
  unfold fund
  omega

theorem big_entry (p m i j e h z : Nat) (hm : 6<m) (hh : h≤1) :
    entry p m i j e h z+371700*h=fund+176400*p := by
  obtain ⟨f,g⟩ := vanish m (min i j) (max i j) e hm
  have t := unshift p m i j e h z hh
  simpa [firstRate,nextRate,f,g,reserve_out i m (.inr hm),reserve_out j m (.inr hm)] using t

end Ternary.Stiltfinch
