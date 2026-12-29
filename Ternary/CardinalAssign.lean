import Ternary.CardinalLinks

/-! Any pressure assignment must send an incoming arrow across every affordable boundary. -/
namespace Ternary.Cardinal
open Lower Chart
set_option maxHeartbeats 3640000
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
/-- At each surviving unmarked row one pressure axis sends its fan of arrows.
Different rows may make unrelated choices. -/
def Assigned (A D : List (Box d)) (W : List (Window d)) (E : Fin d → Fin d → Prop) :=
  ∀ x, Active.count A x=0 → Active.count D x=0 → x∉W →
    ∃ i, Pressure A i x ∧ ∀ j, j≠i → axis x j=none → E i j

theorem all_spokes (p : Double A) (D : List (Box d)) (W : List (Window d)) :
    Assigned A D W (Spoke A) := by
  intro x z _ _
  obtain ⟨i,a⟩ := (of_double p).serves _ z
  exact ⟨i,a,fun _ h s => ⟨h,x,a,s⟩⟩

theorem sealed (c : Assigned A D W E) (h : Source E J) :
    Leaks A D J W := by
  rintro x z y ⟨j,m,s⟩ g
  apply Classical.byContradiction
  intro a
  obtain ⟨i,u,b⟩ := c x z y a
  have t : j≠i := fun e => g i (e ▸ m) u
  exact g i (h.shut j m i (b _ t s)) u

theorem too_large (p : Double A) (c : Assigned A D W E) (h : Source E J)
    (b : r≤8)
    (u : ∀ n, 1≤n → n≤r → n≤d → Room d n A.length D.length W.length) :
    r<J.length := by
  by_cases t : r<J.length
  · exact t
  have l := h.used
  obtain ⟨x,a,z,y,j,v⟩ := exit_row p h.diff rfl l (by omega)
    (u _ l (by omega) (bounded h.diff))
  exact False.elim (y (sealed c h x a z j v))

theorem excess (p : Double A) (c : Assigned A D [] E) (h : Source E J)
    (a : 2≤J.length) (b : J.length≤7) :
    129*2^d≤128*(A.length+2*D.length) :=
  Bristlebird.closed p h.diff rfl a b (sealed c h)

end Ternary.Cardinal
