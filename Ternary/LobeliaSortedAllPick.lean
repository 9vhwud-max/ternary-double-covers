import Ternary.LobeliaSortedAllBelow

/-! Sort just the orientation with a negative unshifted score. -/
namespace Ternary.LobeliaSortedAll
open Cycle Lift
set_option maxHeartbeats 17050000
set_option maxRecDepth 17056

open Lower Chart Auk Eider Blackcap Cassowary
open Stiltfinch (sqGap sqGap_expand)
open LobeliaProfile
open LobeliaRates
open LobeliaBid
open LobeliaPaired
open LobeliaCells
open LobeliaFloors
open LobeliaParity
open LobeliaCost
open LobeliaSorted
open LobeliaTest
open LobeliaShort
open LobeliaMiddle
open LobeliaTwins
open LobeliaPacked
open LobeliaThird
open LobeliaPoint
open LobeliaTail
open LobeliaEndgame
variable {F : Map3} {T : Family}

/-- Sort the lengths in the particular orientation which fails the
    directed bound. We retain all three cyclic terms at this point. -/
theorem redrawn (h : represents F T) (e : sideSum F<27*fund) : 81*fund ≤ allSum F := by
  obtain ⟨s,u,v⟩ := arrange (fun i => (T i).length)
  let U := fun i => T (s.atOld i)
  let G := change sameLabels sameLabels s F
  have hs : represents G U := h.permute s
  have hG : sideSum G=sideSum F := side_move _ _ _ _
  have z : ¬ Large (U 0).length (U 1).length (U 2).length := by
    intro l
    have := on_side hs l
    omega
  have r := remaining u v z
  have b := fits_last u v r
  have ht : rangeFee (U 0).length (U 1).length (U 2).length=true := by
    rcases r with l|⟨l,a,c⟩
    · exact passed_fee u v l
    · exact nine_check u v l a c
  have ab := hs.parity 2 0 1 (by decide) (by decide) (by decide)
  have bc := hs.parity 0 1 2 (by decide) (by decide) (by decide)
  have k := before_sort ab bc b ht
  rw [←hs.build] at k
  have hq : allSum G=allSum F := total_move _ _ _ _
  rw [hq] at k
  exact k

end Ternary.LobeliaSortedAll
