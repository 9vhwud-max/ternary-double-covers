import Ternary.ParrotfinchFour

/-! Gluing independent mask partitions of the physical letter sections. -/
namespace Ternary.Parrotfinch
open Lower Chart
set_option maxHeartbeats 4780000
set_option maxRecDepth 4786

open scoped Classical
open Chart.Step CometInd Coucal Ploverling
variable {d k : Nat} {a b c : Box d} {A B C L M : List (Box d)}
variable {s t u : Side} {v : Fin 3} {G : List (Box (d+1))}
open Duskywing
open Nightowl
variable {x y : Option (Fin 3)}
open Gouldian Active

theorem glue {a b c : Nat} (u : Pay (projected G (some 0)) a)
    (v : Pay (projected G (some 1)) b) (w : Pay (projected G (some 2)) c) :
    Pay G (a+b+c) := by
  obtain ⟨X,p,f⟩ := u
  obtain ⟨Y,q,g⟩ := v
  obtain ⟨Z,r,j⟩ := w
  refine ⟨Nightowl.lift (.one 0) X++Nightowl.lift (.one 1) Y++Nightowl.lift (.one 2) Z,?_,?_⟩
  · rw [List.length_append,List.length_append,lift_length,lift_length,lift_length]
    omega
  rintro ⟨i,x⟩
  have t (P Q : List (Box (d+1))) : tally (P++Q) (i,x)=tally P (i,x)+tally Q (i,x) :=
    Ploverling.plus P Q (fun a => hit a (i,x))
  rw [t,t,pin_mass,pin_mass,pin_mass]
  have y:=f x
  have m:=g x
  have n:=j x
  rw [letter] at y m n
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with e|e|e <;> subst i <;>
    simp [Side.hit] <;> assumption

theorem allocation (h : CometCore.Twice G)
    (u : orders G (some 0)≤4) (v : orders G (some 1)≤4) (w : orders G (some 2)≤4) :
    Pay G (orders G (some 0)-1+(orders G (some 1)-1)+(orders G (some 2)-1)) := by
  have t (i : Fin 3) (e : orders G (some i)≤4) :
      Pay (projected G (some i)) (orders G (some i)-1) := by
    rw [←projection_size] at e ⊢
    exact up_to_four (letter_twice h i) e
  exact glue (t _ u) (t _ v) (t _ w)

end Ternary.Parrotfinch
