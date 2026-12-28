import Ternary.NighthawkEvery

/-! Clipping is strictly better on a realized branch of a mixed cover. -/
namespace Ternary.Nighthawk
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow Nunbird
variable {α : Type} {S : List α} {f : α → Signal d}
  {g : α → Signal (d+1)} {V : List (List (Box d))}

theorem strict_clip :
    Ready 3 Drongo.families Drongo.rowBit ∧ Covered Drongo.families Drongo.rowBit [] ∧
    Railbird.base Drongo.families Drongo.rowBit=7 ∧
    debt Drongo.families 0 3 Drongo.rowBit=1 ∧
    spill Drongo.families Drongo.rowBit=2 := by
  obtain ⟨_,v,s⟩ := Drongo.obstruction
  have h : Good Drongo.families Drongo.rowBit :=
    fun C m => .inr ⟨_,Drongo.valid C m,Drongo.bridge C m⟩
  have u : Covered Drongo.families Drongo.rowBit [] := by
    intro w
    have g : total Drongo.families (fun a => Drongo.rowBit a w)%2=1 := congrFun Drongo.joint w
    omega
  refine ⟨⟨h,by intro k;contradiction,by intro k;contradiction⟩,u,v,?_,s⟩
  rw [debt,s]
  rfl

end Ternary.Nighthawk
