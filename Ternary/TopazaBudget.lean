import Ternary.TopazaPair

/-! Two summable three-index budgets. -/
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

def total3D (g : Charge d) : Triple d :=
  fun i k l => Brant.tally (g i k l)

theorem dirty_sum (h : Double L) :
    triples (total3D (dirty L)) ≤ 12*d^2*mass L := by
  have e : total3D (dirty L) = fun i k l => fee L i k l + fee L i l k := by
    funext i k l; exact tally_add _ _
  rw [e,triple_add,swap_back (fee L)]
  have := fee_cap h
  grind

theorem plus_sum (h : Double L) :
    triples (total3D (plusDiag L)) ≤ 13*d^2*mass L := by
  have e : total3D (plusDiag L) = fun i k l =>
      total3D (dirty L) i k l + (if l=k then 1 else 0)*mass L := by
    funext i k l
    unfold total3D plusDiag
    rw [tally_add,tally_mul]
  have diag : triples (d:=d) (fun _ k l => (if l=k then 1 else 0)*mass L)=d^2*mass L := by
    simp only [triples,axis_mul,sumI_delta,Nat.one_mul,axes_const]
    grind
  rw [e,triple_add,diag]
  have := dirty_sum h
  grind

end Ternary.Topaza
