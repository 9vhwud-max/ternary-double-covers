import Ternary.GoosanderPrice

/-! Certificates for pressure lists on zero through eight axes. -/
namespace Ternary.Goosander
open Lower Chart
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

open Chart.Step
variable {d : Nat} {L : List (Box d)}
open Browncreeper
theorem zero : Floor 0 2 := by
  intro L h
  have e := Browncreeper.even_units h ()
  have y : units L ()≠[] := by
    intro z
    obtain ⟨i,_⟩ := Browncreeper.odd_dir h () z
    exact Fin.elim0 i
  have g := List.length_pos_iff.mpr y
  have m : (units L ()).length≤L.length := List.length_filter_le _ _
  omega

theorem one {L : List (Box 1)} (h : Lit L) : 3 ≤ L.length :=
  step_bound (b := 2) zero
    [1] 0 50400 (by decide +kernel) (by decide +kernel) h

theorem two {L : List (Box 2)} (h : Lit L) : 6 ≤ L.length :=
  step_bound (b := 3) (fun _ => one)
    [1,0,3] 0 100800 (by decide +kernel) (by decide +kernel) h

theorem three {L : List (Box 3)} (h : Lit L) : 11 ≤ L.length :=
  step_bound (b := 6) (fun _ => two)
    [5,0,9] 0 1008000 (by decide +kernel) (by decide +kernel) h

theorem four {L : List (Box 4)} (h : Lit L) : 21 ≤ L.length :=
  step_bound (b := 11) (fun _ => three)
    [3,0,4,2,3] 0 1209600 (by decide +kernel) (by decide +kernel) h

theorem five {L : List (Box 5)} (h : Lit L) : 39 ≤ L.length :=
  step_bound (b := 21) (fun _ => four)
    [0,0,1,2,5,3] 403200 4032000 (by decide +kernel) (by decide +kernel) h

theorem six {L : List (Box 6)} (h : Lit L) : 72 ≤ L.length :=
  step_bound (b := 39) (fun _ => five)
    [0,0,40,72,176,355] 38707200 464486400 (by decide +kernel) (by decide +kernel) h

theorem seven {L : List (Box 7)} (h : Lit L) : 133 ≤ L.length :=
  step_bound (b := 72) (fun _ => six)
    [0,0,126,243,432,1110,1591] 290304000 4064256000
    (by decide +kernel) (by decide +kernel) h

theorem eight {L : List (Box 8)} (h : Lit L) : 247 ≤ L.length :=
  step_bound (b := 133) (fun _ => seven)
    [0,0,900,1770,3265,4975,16275,10178] 4838400000 77414400000
    (by decide +kernel) (by decide +kernel) h

end Ternary.Goosander
