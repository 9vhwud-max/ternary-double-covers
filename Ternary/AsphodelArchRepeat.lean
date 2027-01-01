import Ternary.AsphodelSlantEither

/-! Three strips cannot have three different lateral omissions. -/
namespace Ternary.AsphodelArch
open Cycle Lift
set_option maxHeartbeats 16720000
set_option maxRecDepth 16726

open Lower Chart
variable {d : Nat} {L : List (Box d)} {b e f : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v w z : Window d}
open Whiteneck Violetcap Specklewing
variable {x y a t u r s : Ink}
open Moorhen Olivewing Bluehood Redcrest Ridgetop

open AsphodelWitness AsphodelFuse
open AsphodelLoom
open AsphodelWeft
open AsphodelPulse
open AsphodelEvenness
open AsphodelTrit
open AsphodelBoard AsphodelBoth
open AsphodelLetter
open AsphodelDirection
open AsphodelPosition
open AsphodelPlaces
open AsphodelRemainderPair
open AsphodelThread AsphodelChoice
variable {B C D E F : Box d}
open AsphodelWarp
open AsphodelTrap
open AsphodelLedge AsphodelSquare AsphodelSplit
open AsphodelKey
open AsphodelMate
open AsphodelLink
open AsphodelCrossing
open AsphodelSlant
theorem two_free (x y : Ink) : ∃ t : Ink, x≠t ∧ y≠t := by
  obtain ⟨u,v,ux,vx,uv⟩ := other_two x
  by_cases e : y=u
  · exact ⟨v,vx.symm,by rw [e];exact uv⟩
  exact ⟨u,ux.symm,e⟩

theorem repeats {a b c x : Ink} (pa : x≠a) (pb : x≠b) (pc : x≠c) :
    a=b ∨ a=c ∨ b=c := by
  by_cases f : a=b
  · exact Or.inl f
  by_cases r : a=c
  · exact Or.inr (Or.inl r)
  by_cases s : b=c
  · exact Or.inr (Or.inr s)
  exact (pc (three_ink f r s pa pb)).elim

end Ternary.AsphodelArch
