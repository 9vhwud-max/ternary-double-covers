import Ternary.BluegillScale

/-! Linear interpolation from the number of exceptional occurrences. -/
namespace Ternary.Citrilfinch
open Lower Chart
set_option maxHeartbeats 4740000
set_option maxRecDepth 4746

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola Forktail Stoneturner Saltator Frogmouth
variable {d : Nat} {x y : Window d} {a b c : Box d} {L A B : List (Box d)}
variable {s t : Side} {u : Cut} {k : Nat}
open Chart.Step Mangotree Duskywing Coppersmith Crestedlark Turnstone
open Redhead
open Velvetwing
open Mountainjay
open Pochard
open Redshank
open Heronbill
variable {M : List (Box d)}
open Quailthrush
open Ploverling
variable {C N : List (Box d)}
open Coucal
open Barnowl
open Whitecap
open Longclaw
open Weaverbird
open Waterpipit
open Beecreeper
open Treefinch
open Honeyguide
open Sunangel
open Wryneck
open Orangechat
variable {i : Fin (d+1)} {v : Fin 3}

open Roughleg

open Bluegill

theorem flat_zero {L : List (Box 0)} : Flat L := by
  intro a _ b _
  cases a; cases b; rfl

theorem combine {A B : List (Box (d+1))} {w x y : Nat}
    (h : Model A B) (i : Fin (d+1))
    (u : ∀ v, w*Roughleg.part A i v≤x*Roughleg.part B i v + y) :
    2*(w*A.length)≤2*(x*B.length)+3*y := by
  have r := Nat.add_le_add (Nat.add_le_add (u 0) (u 1)) (u 2)
  rw [←Nat.mul_add,←Nat.mul_add,triple h.first] at r
  have z := congrArg (fun n => x*n) (triple h.last i)
  grind

theorem interpolate (h : Model A B) (n : 0<B.length) {j : Nat} (r : j≤d) :
    2^j*A.length≤2^j*(2*(d-j)*B.length)+2*3^j := by
  induction d generalizing j with
  | zero => exact flat_rate h flat_zero n r
  | succ d ih =>
    by_cases e : Flat B
    · exact flat_rate h e n r
    obtain ⟨i,f⟩ := spreading h.last e
    cases j with
    | zero =>
      have u (v : Fin 3) : 1*Roughleg.part A i v≤(2*d)*Roughleg.part B i v + 2 := by
        simpa only [Roughleg.part,Nat.sub_zero,Nat.pow_zero,Nat.one_mul,Nat.mul_one] using
          ih (h.slice i v) (f v) (j:=0) (by omega)
      have z := combine h i u
      rw [Nat.sub_zero,Nat.pow_zero]
      grind
    | succ j =>
      have u (v : Fin 3) : 2^j*Roughleg.part A i v≤
          (2^j*(2*(d-j)))*Roughleg.part B i v + 2*3^j := by
        rw [Nat.mul_assoc (2^j) (2*(d-j))]
        exact ih (h.slice i v) (f v) (j:=j) (by omega)
      have z := combine h i u
      rw [Nat.succ_sub_succ_eq_sub,Nat.pow_succ,Nat.pow_succ]
      grind

end Ternary.Citrilfinch
