import Ternary.LobeliaBidSetup

/-! Width of the new spread and exact unshifting. -/
namespace Ternary.LobeliaBid
open Cycle Lift
set_option maxHeartbeats 16890000
set_option maxRecDepth 16896

open Lower Chart Auk Eider Blackcap Cassowary
open Stiltfinch (sqGap sqGap_expand)
open LobeliaProfile
open LobeliaRates
theorem unshift (p m i j e h z : Nat) (hh : h≤1) :
    entry p m i j e h z + (271966*h+firstRate p m i j e+3*nextRate p m i j e+
      reserve i m j+reserve j m i) =
    fund+127984*p+2*firstRate p m i j e*h+nextRate p m i j e*(4*z+3*h) := by
  have := first_cap p m i j e
  have := next_cap p m i j e
  have := reserve_cap i m j
  have := reserve_cap j m i
  apply Nat.sub_add_cancel
  unfold fund
  omega

theorem big_entry (p m i j e h z : Nat) (hm : 6<m) (hh : h≤1) :
    entry p m i j e h z+271966*h=fund+127984*p := by
  obtain ⟨f,g⟩ := vanish m (min i j) (max i j) e hm
  have t := unshift p m i j e h z hh
  simpa [firstRate,nextRate,f,g,reserve_out i m j (.inr hm),reserve_out j m i (.inr hm)] using t

end Ternary.LobeliaBid
