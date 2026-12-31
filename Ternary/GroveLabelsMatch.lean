import Ternary.GroveLabelsShift

/-! Injective evaluation at each prescribed letter. -/
namespace Ternary.GroveLabels
open Cycle Lift
set_option maxHeartbeats 9430000
set_option maxRecDepth 9436

open Greyshrike (glue glue_hit)
open ForkBoard (Floor tensor prod)
open ForkCells (rect)
variable {α β γ δ : Type} {m n k r : Nat} {R P Q S : Floor}
open GroveSeed (Slice after)
open GroveRoot (left right tagL tagR)
variable {s : R.Key → Nat} {f : P.Key → Nat} {g : Q.Key → Nat}
def column (L : List (Slice R P)) (i : R.Key) := L.map fun e => e.key i

structure Match (s : R.Key → Nat) (f : P.Key → Nat)
    (L : List (Slice R P)) : Prop where
  shift : ∀ e∈L, Shift s f e
  distinct : ∀ i, (column L i).Nodup

theorem unused {L : List (Slice R P)} (h : Match s f L)
    (p : 2*L.length<P.keys.length) (i : R.Key) :
    ∃ Y : List P.Key, Y.Nodup ∧ P.keys.length≤2*Y.length ∧
      ∀ e∈L, e.key i∉Y := by
  obtain ⟨Y,d,t,e⟩ := GroveSpine.leftover (P:=P) (h.distinct i)
  rw [column,List.length_map] at t
  refine ⟨Y,d,by omega,?_⟩
  exact fun r a => e _ (List.mem_map.mpr ⟨r,a,rfl⟩)

theorem unique {L : List (Slice R P)} (h : Match s f L) {i : R.Key}
    {e e' : Slice R P} (a : e∈L) (b : e'∈L) (t : e.key i=e'.key i) : e=e' :=
  GroveSpine.unique (f:=fun v : Slice R P => v.key i) (h.distinct i) a b t

end Ternary.GroveLabels
