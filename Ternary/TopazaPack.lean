import Ternary.TopazaBudget

/-! Integrate the missing index before spending the three-axis budget. -/
namespace Ternary.Topaza
open Lower Chart
set_option maxHeartbeats 5770000
set_option maxRecDepth 5776

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v z : Window d}
open scoped Classical
open Whiteneck
open Violetcap
open Specklewing
variable {f : Weight d} {R : Nat}
open Whiskerwing

noncomputable def charged (L : List (Box d)) (f : Weight d) (g : Charge d) : Quad d :=
  fun i j k l => Brant.tally (fun z => purse L f j k z * g i k l z)

theorem swap_rows (g : Quad d) :
    quads (fun i j k l => g j i k l) = quads g :=
  across (fun i j => sumI (fun k => sumI (fun l => g j i k l)))

theorem last_row (g : Quad d) :
    quads g = triples (fun i k l => sumI (fun j => g i j k l)) := by
  apply axis_eq
  intro i
  exact ((swap_front (g i)).symm.trans
    (swap_back (fun a b c => g i b a c)).symm)

theorem pack (hf : ∀ x, f x * degree L x ≤ R*d) (g : Charge d) :
    quads (charged L f g) ≤ (2*R*d)*triples (total3D g) := by
  rw [last_row,←triple_mul]
  apply triple_mono
  intro i k l
  have t := census_mono 1 1 (fun z => Nat.mul_le_mul_right (g i k l z) (purse_cap hf k z))
  change Brant.tally (fun z => (sumI fun j => purse L f j k z)*g i k l z) ≤
    Brant.tally (fun z => 2*R*d*g i k l z) at t
  simp only [←axis_mul,tally_axes,tally_mul] at t
  exact t

end Ternary.Topaza
