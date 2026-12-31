import Ternary.LakejayInduct

/-! Factor a two-coordinate query product. -/
namespace Ternary.Pearlwing
open Cycle Lift
set_option maxHeartbeats 7410000
set_option maxRecDepth 7416

open Rustywing (Hue)
open Amberwing (tag)
open Dawnfinch (sign dot total Flag Chart)
open Waterjay (coord MatrixAt)
open Marshjay (cut)
open Larkjay (put self other same twice swap)
open Greenjay (mulAll rest)
variable {d k : Nat}
open Lakejay
open Greenjay (two_factors)

abbrev Grid (n : Nat) := Fin n → Flag → Int

def factors (g : Grid d) (r : Flags d) : Fin d → Int := fun i => g i (r i)

def cost (g : Grid d) (r : Flags d) : Int := mulAll (factors g r)

def slope (f : Flag → Int) := f none-total (fun a => f (some a))

theorem edit (g : Grid d) (r : Flags d) (i : Fin d) (a : Flag) :
    factors g (put r i a)=put (factors g r) i (g i a) := by
  funext j
  by_cases p : j=i <;> simp [put,p,factors]

theorem read (g : Grid d) (r : Flags d) {i j : Fin d} (n : i≠j) (a b : Flag) :
    cost g (put (put r j b) i a)=g i a*g j b*rest i j (factors g r) := by
  rw [cost,edit,edit,two_factors _ n]

theorem first (g : Grid d) (r : Flags d) {i j : Fin d} (n : i≠j)
    (u : r i=none) (b : Flag) :
    diff i (cost g) (put r j b)=slope (g i)*g j b*rest i j (factors g r) := by
  have t : put (put r j b) i none=put r j b := by
    rw [←u,swap _ n.symm,same]
  have y := read g r n none b
  rw [t] at y
  simp only [diff,freeze,y,read g r n,slope,total,Int.sub_mul,Int.add_mul]

end Ternary.Pearlwing
