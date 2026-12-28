import Ternary.BabblerRecode

/-! All three directions have saturated planes. -/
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

theorem planes {V : List (List (Box 3))} (h : Filled V) (n : V.length≤7) :
    Rich V t4 ∧ Rich V t5 ∧ Rich V t6 := by
  obtain ⟨p,x,y,z,e,f,g,_⟩ := equality h n
  have a4 (e : freq V t4=1) : Rich V t4 := by
    apply exact_row h rfl (by omega)
    rw [sum_eight V (fun s => cap s t4)]
    change 1*freq V t0+0*freq V t1+2*freq V t2+2*freq V t3+
      6*freq V t4+0*freq V t5+0*freq V t6+0*freq V t7≤9
    omega
  have a5 (e : freq V t5=1) : Rich V t5 := by
    apply exact_row h rfl (by omega)
    rw [sum_eight V (fun s => cap s t5)]
    change 1*freq V t0+2*freq V t1+0*freq V t2+2*freq V t3+
      0*freq V t4+6*freq V t5+0*freq V t6+0*freq V t7≤9
    omega
  have a6 (e : freq V t6=1) : Rich V t6 := by
    apply exact_row h rfl (by omega)
    rw [sum_eight V (fun s => cap s t6)]
    change 1*freq V t0+2*freq V t1+2*freq V t2+0*freq V t3+
      0*freq V t4+0*freq V t5+6*freq V t6+0*freq V t7≤9
    omega
  exact ⟨a4 e,a5 f,a6 g⟩

end Ternary.Babbler
