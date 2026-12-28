import Ternary.NighthawkTight

/-! Every source of a broad pair has at least two occurrences in each class. -/
namespace Ternary.Raven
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
open Nighthawk
variable {V : List (List (Box d))} {B : List (Box d)} {a b : Box d}
  {x y : Fin d}

def countSide (i : Fin d) (v : Fin 3) (b : Box d) :=
  if axis b i=.omitOne v then 1 else 0

theorem two_sides (h : broad A x y) (v : Fin 3) :
    2≤total A (countSide x v) := by
  obtain ⟨b,m,t,_⟩ := h v (.one 0)
  obtain ⟨c,n,p,q⟩ := h v (axis b y)
  have u : b≠c := by rintro rfl;exact q rfl
  have g := Fruitcrow.twice_total (countSide x v) m n u
  simpa [countSide,t,p] using g

theorem all_sides (A : List (Box d)) (i : Fin d) :
    total A (countSide i 0)+total A (countSide i 1)+total A (countSide i 2) ≤ A.length := by
  rw [←total_plus,←total_plus]
  have t : ∀ s : Side, (if s=.omitOne 0 then 1 else 0)+
      (if s=.omitOne 1 then 1 else 0)+(if s=.omitOne 2 then 1 else 0)≤1 := by
    intro s;cases s <;> rename_i w <;> revert w <;> decide
  have e := total_le A _ (fun _ => 1) (fun b _ => t (axis b i))
  rw [total_const,Nat.one_mul] at e
  exact e

theorem length_six (h : broad A x y) : 6≤A.length := by
  have := two_sides h 0;have := two_sides h 1;have := two_sides h 2
  have := all_sides A x;omega

theorem balanced (h : broad A x y) (n : A.length=6) (v : Fin 3) :
    total A (countSide x v)=2 := by
  have := two_sides h 0;have := two_sides h 1;have := two_sides h 2
  have := all_sides A x
  rcases show v=0 ∨ v=1 ∨ v=2 by omega with rfl|rfl|rfl <;> omega

end Ternary.Raven
