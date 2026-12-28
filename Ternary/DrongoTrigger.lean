import Ternary.DrongoCover

/-! At the star prefix all direct marks vanish; each second bit saves one. -/
namespace Ternary.Drongo
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow

def cloud (w : Window 3) : Window 6 := (none,none,none,w)
def rowBit (C : List (Box 6)) : Signal 3 := fun w => bit C (cloud w)

theorem no_masks (w : Window 3) : total filler (mark (cloud w))=0 := by
  have k (u : Window 5) := mark_crop none filler u
  have g (u : Window 4) := mark_crop none (crop none filler) u
  have e := mark_crop none (crop none (crop none filler)) w
  rw [dominoes.2] at e
  exact (k (none,none,w)).trans ((g (none,w)).trans e)

theorem pure_trigger : families.all (fun C => decide (crop none (crop none (crop none C))=[]))
    =true := by decide +kernel

theorem individual : families.map (fun C => save (rowBit C))=[1,1,1,1,1,1,1] := by
  decide +kernel

theorem private_price : Railbird.base families rowBit=7 := by
  unfold Railbird.base total;rw [individual];rfl

end Ternary.Drongo
