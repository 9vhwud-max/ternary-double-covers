import Ternary.FruitcrowRich

/-! At least two different planes have six points in every seven-row cover. -/
namespace Ternary.Fruitcrow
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
variable {P : List (Box 3)} {V : List (List (Box 3))}

theorem two_planes (h : Filled V) (n : V.length≤7) :
    (Rich V t4 ∧ Rich V t5) ∨ (Rich V t4 ∧ Rich V t6) ∨ (Rich V t5 ∧ Rich V t6) := by
  have q := seven h n
  unfold PatternSeven TightSeven at q
  obtain ⟨p,x,y,z,g⟩ := q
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
  rcases g with t|t|t|t
  · exact .inl ⟨a4 t.1,a5 t.2.1⟩
  · exact .inr (.inr ⟨a5 t.2.1,a6 t.2.2.1⟩)
  · exact .inr (.inl ⟨a4 t.1,a6 t.2.2.1⟩)
  exact .inl ⟨a4 t.1,a5 t.2.1⟩

end Ternary.Fruitcrow
