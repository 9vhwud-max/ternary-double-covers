import Ternary.RiverternJoint

/-! A six-mask identity for three triples of even weight. -/
namespace Ternary.Blackbun
open Lower Chart
set_option maxHeartbeats 4860000
set_option maxRecDepth 4866

open scoped Classical
open Chart.Step CometInd Coucal Ploverling
variable {d k : Nat} {a b c : Box d} {A B C L M : List (Box d)}
variable {s t u : Side} {v : Fin 3} {G : List (Box (d+1))}
open Duskywing
open Nightowl
variable {x y : Option (Fin 3)}
open Gouldian Active
open Parrotfinch
open Jackalhawk
open Crestedhawk
open Yellowcrown
variable {i : Fin (d+1)} {l m n r : Box (d+1)}

open Tuftbill
variable {w : Side} {f : Box d}
open Leaflove
open Halfcollar
open Rivertern

/-- Three bits of even total, including the zero row. -/
def Row (x y z : Nat) :=
  (x=0 ∧ y=0 ∧ z=0) ∨ (x=0 ∧ y=1 ∧ z=1) ∨
  (x=1 ∧ y=0 ∧ z=1) ∨ (x=1 ∧ y=1 ∧ z=0)

theorem xor_row {x y z : Nat} (b : y≤1) (c : z≤1) (r : (y+z)%2=x) : Row x y z := by
  unfold Row
  omega

theorem side_row (e : SumSide s t u) (j : Fin 3) : Row (u.hit j) (s.hit j) (t.hit j) :=
  xor_row (by have := side_bit s j;omega) (by have := side_bit t j;omega) (e j)

theorem box_row (e : SumBox a b c) (p : Point d) : Row (hit c p) (hit a p) (hit b p) :=
  xor_row (hit_small _ _) (hit_small _ _) (e p)

theorem head_row (v : Fin 3) :
    Row ((Side.omitOne 0).hit v) ((Side.omitOne 1).hit v) ((Side.omitOne 2).hit v) ∧
    Row ((Side.omitOne 0).hit v) ((Side.omitOne 2).hit v) ((Side.omitOne 1).hit v) := by
  unfold Row
  revert v
  decide +kernel

/-- All six permutations, and a disjoint partition of the same support. -/
theorem six_terms {h j k z s t g a b : Nat} (e : Row h j k) (p : Row z s t) (q : Row g a b) :
    2*((h*k)*(t*b)+((h*j)*(s*a)+(j*((z*t)*a)+(k*((z*s)*b)+(k*(s*(g*a))+j*(t*(g*b)))))))=
      h*(s*a+t*b)+(j*(t*g+z*a)+k*(s*g+z*b)) := by
  rcases e with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    rcases p with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    rcases q with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> rfl

end Ternary.Blackbun
