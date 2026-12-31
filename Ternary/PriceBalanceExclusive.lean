import Ternary.PriceBalanceUnique

/-! The center color of any double trigger is determined. -/
namespace Ternary.PriceBalance
open Cycle Lift
set_option maxHeartbeats 8690000
set_option maxRecDepth 8696

open Rustywing (Hue)
open Marshjay (Colors Bits)
open Larkjay
open Rainjay (observe see_edit)
open Bronzejay (Six Atlas)
open TagProjection
open PriceTerm (live Drop)
open PriceEnd (Clean)
variable {d : Nat}
open PriceMap (Plane Cross)
open PriceAffine (colors alternative transpose two_only pick)
open PriceOffset (Rich)
def Crowded (u : Six → Hue) (s : Six) (a : Hue) :=
  ∃ z, Rich u z ∧ z≠u s ∧ z≠a

theorem exclusive {u : Six → Hue} {s : Six} {a b : Hue}
    (p : Crowded u s a) (q : Crowded u s b)
    (e : a≠u s) (f : b≠u s) : a=b := by
  obtain ⟨z,h,i,j⟩ := p
  obtain ⟨v,k,l,m⟩ := q
  have r := unique h k i l
  subst v
  exact PriceAffine.colors f (Ne.symm m) (Ne.symm i) e (Ne.symm j)

theorem crowded {F : Plane} {u v : Six → Hue} {a b : Hue} {s t : Six}
    (c : Cross F u v a b s t) : Crowded u s a :=
  ⟨u t,PriceOffset.rich c,c.uniqueU t (Ne.symm c.ne),(c.row a b (.inl rfl)).off t c.second⟩

end Ternary.PriceBalance
