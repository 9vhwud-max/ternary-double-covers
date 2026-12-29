import Ternary.TinkerbirdUnique

/-! A guarded shortage leaves a short mask list on the same exterior slice. -/
namespace Ternary.Elepaio
open Lower Chart
set_option maxHeartbeats 3250000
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
variable {i : Fin d} {N : List (Box d)} {Y : Path (Fin d)}
open Songlark Treepie
open Tinkerbird
theorem root (t : Safe A M []) (z : mass id A []=0) : Net M [] 1 := by
  rw [mass_empty] at z
  obtain rfl := List.eq_nil_of_length_eq_zero z
  intro x _ h
  have w := t x (h.resolve_left (by decide))
  change 1≤Active.count M x
  simpa [Paid,NovaCover.mark,Active.count,CometCore.bit,total] using w

theorem outside {x : Window d}
    (m : External ((j,u)::relabel (old j) X) (extendAt x j u)) : External X x := by
  obtain ⟨k,e,b⟩ := m
  have z : k≠j := by
    intro w
    subst k
    exact e (by simp)
  obtain ⟨a,rfl⟩ := old_onto j k z
  rw [old_window] at b
  exact ⟨a,Classical.byContradiction (fun h => inherited_axis a h j u e),b⟩

theorem required (s : Valid X) (r : Weka.Guard A X) (t : Safe A M X)
    (z : mass id A X=0) : Net M X 1 := by
  induction d with
  | zero =>
    cases X with
    | nil => exact root t z
    | cons a _ => exact Fin.elim0 a.1
  | succ d ih =>
    cases X with
    | nil => exact root t z
    | cons a Z =>
      obtain ⟨j,u⟩ := a
      obtain ⟨f,c⟩ := List.nodup_cons.mp s
      obtain ⟨Y,rfl⟩ := shrink_path j f
      rw [mass_cut] at z
      have q := ih (original (old_inj j) c) (Weka.descend r) (Weka.safe r t) z
      intro w a b
      obtain ⟨y,g,rfl⟩ := unlift a
      rw [count_cut]
      exact q _ g (.inr (outside (b.resolve_left (by decide))))

theorem critical (s : Valid X) (r : Weka.Guard A X) (t : Safe A M X)
    (c : mass id A X+mass id M X<2^(d-X.length)) :
    Short M X ∧ mass id A X=0 := by
  have z := Weka.empty s r t c
  exact ⟨⟨s,required s r t z,by omega⟩,z⟩

end Ternary.Elepaio
