import Ternary.TanglejayResidue

/-! Exterior tests for the aggregate signed term of a pair. -/
namespace Ternary.Reedfin
open Cycle Lift
set_option maxHeartbeats 7430000
set_option maxRecDepth 7436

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
open Pearlwing
open Firejay (Book Query level value quiet)
open Mistjay (charge)
open Tanglejay

abbrev Tariff (n : Nat) := Fin n → Side → Int

def outside (b : Box d) (t : Tariff d) : Fin d → Int := fun i => t i (coord b i)

def weight (i j : Fin d) (t : Tariff d) (b : Box d) :=
  sign (coord b i)*sign (coord b j)*rest i j (outside b t)

/-- The mixed term vanishes after every compatible test of the remaining sides. -/
def Vanishes (L : List (Box d)) (i j : Fin d) :=
  ∀ t : Tariff d, (∀ l, Fair (t l)) → (L.map (weight i j t)).sum=0

theorem terms (u : Bool) (r : Flags d) {i j : Fin d} (n : i≠j)
    (o : r i=none) (p : r j=none) (b : Box d) :
    diff j (diff i (cost (layout b u))) r=weight i j (fun l => bill u (r l)) b := by
  rw [product _ _ n o p]
  have t : slope (layout b u i)*slope (layout b u j)=sign (coord b i)*sign (coord b j) :=
    pair _ _ u
  rw [t]
  rfl

theorem each (u : Bool) (r : Flags d) {i j : Fin d} (n : i≠j)
    (o : r i=none) (p : r j=none) {L : List (Box d)} (h : Vanishes L i j) :
    diff j (diff i (prices L u)) r=0 := by
  have t := Pearlwing.sum L (fun b => cost (layout b u)) i j r
  simp only [terms u r n o p] at t
  exact t.trans (h _ (fun l => fair u (r l)))

end Ternary.Reedfin
