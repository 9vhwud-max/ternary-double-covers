import Ternary.RussetwingActive

/-! Transfer by the empty list on an inactive face. -/
namespace Ternary.Russetwing
open Lower Chart
set_option maxHeartbeats 5510000
set_option maxRecDepth 5516

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d k : Nat} {e f : Sheet d} {b c : Box d} {A D M : List (Box d)}
  {B : List (Box (d+1))} {V : List (List (Box d))} {w : Window d}
open Ravenhawk
open Fairyfly
open Bandbird
open Hihi
open Monarchfly
open Goldenthroat
open Pinkwing
open Silveryeye

variable {r : Frame d k}

theorem inactive (h : Prescribed f A) (g : Even A)
    (a : ∀ x, ¬Shadow f (plug r w x)) : Transfer r w A := by
  refine ⟨[],sound_nil _,fun x => ?_⟩
  rw [bit_off h g (a x),charge_off h (a x),first_off h (a x)]
  simp [bit,charge,total,flag]

theorem switch (p : Shape r e) (l : Links e f) (a : Shadow e w)
    (h : Suitable f A) (g : Even A) : Transfer r w A := by
  by_cases z : Shadow f w
  · exact active (l p w a z) z h.1 g (h.2 (l p w a z))
  exact inactive h.1 g (fun x b => z ((simultaneous p l a x).mp b))

theorem silent (h : Prescribed e A) (g : Even A) (a : ¬Shadow e w) :
    bit A w=0 ∧ charge A w=0 ∧ flag A w=0 :=
  ⟨bit_off h g a,charge_off h a,first_off h a⟩

end Ternary.Russetwing
