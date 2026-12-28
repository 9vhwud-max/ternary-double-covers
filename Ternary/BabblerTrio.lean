import Ternary.BabblerPlanes

/-! The three original signals cannot coincide. -/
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

def Special (f : Signal 3) := ¬Strong f ∧
  ∃ z : Pattern 3, Nene.capacity z=4 ∧ sumAt z f=6

def Offers (S : List α) (u : α → Signal 3) (z : Pattern 3) :=
  ∃ a∈S, Special (u a) ∧
     ∃ C : List (Box 3), Panel C ∧ u a=firstBit C ∧ shape C=z ∧ sumAt z (firstBit C)=6

theorem three_rows (h : Good S u) (e : Covered S u B)
    (k : Railbird.base S u+B.length≤7) :
    Offers S u t4 ∧ Offers S u t5 ∧ Offers S u t6 := by
  obtain ⟨H,W,p,q,l,m,g⟩ := origin h
  obtain ⟨T,v,n⟩ := recode p q (B:=B) (fun w => by rw [←m];exact e w) (by omega)
  obtain ⟨a,b,c⟩ := planes v n
  have r (z : Pattern 3) (j : Rich (Nene.paid W++Nene.atoms T) z)
      (s : Nene.capacity z=4) : Offers S u z := by
    obtain ⟨C,t,i,x,y⟩ := Nene.from_panel j s
    obtain ⟨d,w,f,o⟩ := g C (List.mem_filter.mp t).1
    exact ⟨d,w,⟨f,z,s,by rw [o];exact y⟩,C,i,o,x,y⟩
  exact ⟨r _ a rfl,r _ b rfl,r _ c rfl⟩

end Ternary.Babbler
