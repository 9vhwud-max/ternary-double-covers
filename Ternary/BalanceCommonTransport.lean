import Ternary.BalanceCommonRelabel

/-! Transport the floor and upper budget to a canonical layout. -/
namespace Ternary.BalanceCommon
open Cycle Lift
set_option maxHeartbeats 8490000
set_option maxRecDepth 8496

open Rustywing (Hue)
open Marshjay (Bits Colors)
open Bronzejay (Six Atlas Twice)
open TagProjection
open BalanceRigid (Grid Signed mass good bad)
open BalanceMatch (at3 Physical)
open BalanceExtend (Positive Cheap)
variable {d : Nat}
open BalanceSpread (Cell Profile Data Fees applyAt charge scale Test Cap refute)
open BalanceBoth (pack link block linkSigns blockSigns)
theorem biject {W : Atlas d} {i j l : Fin d} {p : Six → Six} {A : Profile}
    {u v w : Hue → Hue} (c : Layout W i j l p A u v w)
    {F : Data} {S : Six → Bool} {T : Nat} (b : Cheap W i j l S T F) :
    Test A (fun s => S (p s)) (fun s => F (p s)) T := by
  obtain ⟨a,m,e⟩ := b
  refine ⟨?_,?_,fun s => e _⟩
  · rintro ⟨x,y,z⟩
    have t := a (u x) (v y) (w z)
    rw [←BalanceBoth.remap p c.order] at t
    have k (s : Six) :
        at3 (F (p s)) (W (p s) i) (W (p s) j) (W (p s) l) (u x) (v y) (w z)=
        applyAt (F (p s)) (A s) (x,y,z) := by
      obtain ⟨r,g,h⟩ := c.labels s
      rw [r,g,h]
      simp only [applyAt,at3,preserve c.first,preserve c.second,preserve c.last]
    simpa only [k] using t
  rw [←BalanceBoth.remap p c.order] at m
  exact m

end Ternary.BalanceCommon
