import Ternary.BeardedreedlingCount

/-! The two cells are disjoint, so there is an extra factor of two. -/
namespace Ternary.Beardedreedling
open Lower Chart
set_option maxHeartbeats 4330000
set_option maxRecDepth 4336

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {i : Fin d} {v : Fin 3} {u : Cut}
open Skatebird Forktail Stoneturner Saltator
variable {s t : Side}
open Mangotree Turnstone Chart.Step
variable {r : Layout d}
open Crestedlark
variable {k : Nat}
variable {p q : Nat}
open Coppersmith Duskywing
variable {A B : List (Box d)}
open Silverbill
open Waterthrush
variable {I : List (Fin d)}
open Silverwing
variable {C : List (Box d)}
open Owlfinch
open Seagull
theorem disjoint (h : Double L) (w : L.Perm (b::A)) (u : c∈A) (v : a∈A) (n : c≠a) :
    ¬Triple b c a := by
  rintro ⟨y,g,j,k⟩
  obtain ⟨C,p⟩ := front u v n
  have t : total L (fun c => hit c y)=2 := h y
  rw [total_perm (w.trans (p.cons b)),total_cons,total_cons,total_cons] at t
  omega

theorem halving (p : live b c) (q : live b a) (n : ¬Triple b c a) :
    2^(1+distance [] b c a)*jointCount b c a≤2^d := by
  have z : 1≤clash b c a := Nat.one_le_iff_ne_zero.mpr (fun f => n (meet_of_zero f))
  have g : 2^(1+distance [] b c a)≤2^(distance [] b c a+clash b c a) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have := Nat.mul_le_mul_right (jointCount b c a) g
  rwa [overlap_count p q] at this

theorem price (b c a : Box d) :
    Seagull.triple [] b c a=(distance [] b c a-2)*jointCount b c a := by
  unfold Seagull.triple Owlfinch.toll jointCount
  rw [census_mul]

end Ternary.Beardedreedling
