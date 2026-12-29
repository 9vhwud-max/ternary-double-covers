import Ternary.LongspurGuard

/-! Pass a pin through another cut, or discharge it at its own cut. -/
namespace Ternary.Longspur
open Lower Chart
set_option maxHeartbeats 3660000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
open Treecreeper
variable {X : Path (Fin d)} {j : Fin (d+1)} {u : Cut}
open Broadbill Fernbird
open Weka
variable {i : Fin d} {x : Window d}
open Browncreeper
variable {D Q : List (Box d)} {J K : List (Fin d)} {q r : Nat}
variable {W : List (Window d)} {Y : List (Window (d+1))}
open Hornedowl
variable {b c e k : Nat}
open Mistletoebird Meadowlark
open Rosyfinch
variable {m w s : Nat}
open Bristlebird
variable {E H : Fin d → Fin d → Prop}
open Cardinal
variable {n a t v : Nat} {P L₁ : Window d → Prop} {F : Fin d → Window d → Prop}
open Gumleaf
variable {S T : Window d → Prop} {R : Window (d+1) → Prop}
def Splits (j : Fin (d+1)) (J : List (Fin d)) (R : Window (d+1) → Prop) (q : Nat) :=
  ∃ a : Cut → Nat, Greylag.four a≤2*q ∧
    ∀ u, Guard J (fun x => R (extendAt x j u)) (a u)

theorem cut_pin (e : i∉J) (D : List (Box (d+1)))
    (h : ∀ x, R x → axis x (old j i)=none ∧ 0<Active.count D x) :
    Splits j J R D.length := by
  refine ⟨_,Nat.le_of_eq (Hawkfinch.balance D j),?_⟩
  intro u
  refine .pinned i e (takeCut D j u) ?_
  intro x z
  rw [←count_cut,←old_window x j u i]
  exact h _ z

theorem resolve (D : List (Box (d+1)))
    (h : ∀ x, R x → axis x j=none ∧ 0<Active.count D x) :
    Splits j J R D.length := by
  refine ⟨fun u => match u with | none => 2*(takeCut D j none).length | some _ => 0,?_,?_⟩
  · have := Woodswallow.cut_length D j none
    simp [Greylag.four];omega
  rintro (_|u)
  · refine .whole (takeCut D j none) ?_
    intro x z
    rw [←count_cut]
    exact (h _ z).2
  refine empty ?_
  intro x z
  have e := (h _ z).1
  rw [at_new] at e
  contradiction

end Ternary.Longspur
