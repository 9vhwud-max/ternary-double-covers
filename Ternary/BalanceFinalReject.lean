import Ternary.BalanceFinalOrient

/-! Reject an actual locked triple with either canonical geometry. -/
namespace Ternary.BalanceFinal
open Cycle Lift
set_option maxHeartbeats 8500000
set_option maxRecDepth 8506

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
open BalanceCommon (Layout palette colors)
theorem reject {W : Atlas d} {g : Tables d} {i j l : Fin d}
    (f : Full W) (h : Exact W g) (n : bill g≤2^d)
    (a : TagMap.Triple W g i j l) {S : Six → Bool} (m : Positive g i j l S)
    {p : Six → Six} {A : Profile} {u v w : Hue → Hue}
    (c : Layout W i j l p A u v w)
    {x : Bool} (k : (A=link ∧ (fun s => S (p s))=linkSigns x) ∨
      (A=block ∧ (fun s => S (p s))=blockSigns x)) : False := by
  obtain ⟨F,r⟩ := BalanceExtend.compact f h n a m
  have y := BalanceCommon.biject c r
  rcases k with ⟨v1,b⟩|⟨v1,b⟩
  · rw [v1,b] at y
    exact link_impossible _ (Nat.two_pow_pos d) y
  rw [v1,b] at y
  exact block_impossible _ (Nat.two_pow_pos d) y

end Ternary.BalanceFinal
