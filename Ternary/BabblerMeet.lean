import Ternary.BabblerCost

/-! Recover intersections of individual signal supports. -/
namespace Ternary.Babbler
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
open Nighthawk Fruitcrow
variable {u : α → Signal 3} {B : List (Box 3)} {r : Pattern 3}

def MeetPoint (f g : Signal 3) : Prop :=
  ∃ x : Point 3, 2≤f (Nene.here x)+g (Nene.here x)

def TripleRows (S : List α) (u : α → Signal 3) :=
  ∃ a∈S, ∃ b∈S, ∃ c∈S, a≠b ∧ a≠c ∧ b≠c ∧
    Special (u a) ∧ Special (u b) ∧ Special (u c) ∧
    MeetPoint (u a) (u b) ∧ MeetPoint (u a) (u c) ∧ MeetPoint (u b) (u c)

theorem transverse {f g : Fin 3 → Nat}
    (h : f 0+f 1+f 2=2) (e : g 0+g 1+g 2=2) :
    ∃ v, 2≤f v+g v := by
  by_cases l : 2≤f 0+g 0
  · exact ⟨0,l⟩
  by_cases k : 2≤f 1+g 1
  · exact ⟨1,k⟩
  exact ⟨2,by omega⟩

theorem distinct {x y : Pattern 3} {a b : α} {C : List (Box 3)}
    (p : Panel C) (l : u a=firstBit C) (m : shape C=x)
    (k : sumAt y (u b)=6) (w : cap x y<6) : a≠b := by
  rintro rfl
  have v := bound (fitting p) y
  rw [m] at v
  rw [l] at k
  omega

end Ternary.Babbler
