import Ternary.TailorbirdMonotone

/-! The strict binary bound for width seven on the unpatchable core. -/
namespace Ternary.Tailorbird
open Lower Chart
set_option maxHeartbeats 3710000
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
open Longspur
open Bluefinch
open Whistler
variable {U₀ : Nat → Nat → Prop}
open Clapperrail
open Scarletwing
theorem dimension (p : Double A) (t : A.length≤2^d) : 10≤d := by
  by_cases a : d≤8
  · have v : ∀ j : Fin 9, 2^j.val<Treepipit.value j.val+Treepipit.extra j.val := by decide +kernel
    have y : 2^d<Treepipit.value d+Treepipit.extra d := v ⟨d,by omega⟩
    have := Treepipit.full a A p
    omega
  by_cases b : d=9
  · subst d;have := Darter.size9 p;omega
  omega

theorem eight (p : Double A) (t : A.length≤2^d) (f : ChoiceRows A F)
    (h : Source (Wall A F (Paired d)) J) :
    8≤J.length := by
  have y := dimension p t
  exact source_bound p f (all_pairs y (by decide)) (by decide) (by omega) (paired_pass y t) h

theorem strong_core (p : Double A) (t : A.length≤2^d) (f : ChoiceRows A F)
    (u : Paired d q 0) : ¬Malkoha.Width A (Woodswallow.Core A q) 7 := by
  have y := dimension p t
  exact core_bound p f (all_pairs y (by decide)) u (by decide) (by decide) (by omega) (paired_pass y t)

theorem strict (p : Double A) (u : Malkoha.Width A (Woodswallow.Core A 3) 7) :
    2^d<A.length := by
  apply Nat.lt_of_not_ge
  intro t
  exact strong_core p t (Gumleaf.full p) (all_pairs (dimension p t) (by decide)) u

theorem more_core (p : Double A) (t : A.length≤2^d) (u : Direct d q 0) :
    ¬Malkoha.Width A (Woodswallow.Core A q) 7 := by
  have y := dimension p t
  have z : Direct d 0 0 := by
    simp only [Direct,Total,Cost,Nat.mul_zero,Nat.add_zero]
    have a : 0<3^(d-1) := Nat.pow_pos (by decide)
    have b : 0<4^(d-7) := Nat.pow_pos (by decide)
    omega
  exact core_bound p (Gumleaf.full p) z u (by decide) (by decide) (by omega) (direct_pass y t)

end Ternary.Tailorbird
