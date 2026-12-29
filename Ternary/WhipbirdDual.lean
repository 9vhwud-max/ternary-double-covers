import Ternary.WhipbirdTicket

/-! Apply a finite list of inequalities in depth rather than dimension. -/
namespace Ternary.Whipbird
open Lower Chart
set_option maxHeartbeats 4260000
set_option maxRecDepth 4266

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
open Coppersmith
open Broadwing
open Striatedfinch Swamphen
variable {A B D : Nat}
theorem dual (h : Double L) (a : Shallow L D) (t : Ticket (D+1) k p q A B) :
    Fits L k p q A B := by
  have f (b) (u : b∈L) (c) (v : c∈L) :
      debit k p q b c+debit k p q c b ≤
        A*ends b c+2*B*(2^d*adj b c) := by
    have s := Whipbird.single a t u v
    have w := Whipbird.single a t v u
    rw [reverse_adj c b] at w
    unfold ends
    grind
  have r := Pinkfoot.duo_le f
  conv at r => rhs;rw [Crestedlark.add,Mangotree.scale,Mangotree.scale,Mangotree.scale,endsTotal h]
  unfold Fits account CometInd.edges
  grind

theorem from_degree (h : Double L) (u : 0<p+q) (a : MaxDegree L (D+2))
    (t : Ticket (D+1) k p q A B) (v : Low L k p q A B) : 2^d≤L.length :=
  Whipbird.confirm h u (dual h (shallow h a) t) v

end Ternary.Whipbird
