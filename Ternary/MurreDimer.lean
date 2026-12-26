import Ternary.MurreTips

/-! Lifting along a single layer and building one transverse edge. -/
namespace Ternary.Murre
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Lapwing
open scoped Classical
variable {d k m : Nat} {α : Type}

def tile (s : Side) (A : List (Box d)) : List (Box (d+1)) := A.map (fun z => (s,z))

theorem tile_tally (s : Side) (A : List (Box d)) (x : Point (d+1)) :
    tally (tile s A) x = s.hit x.1 * tally A x.2 := by
  change total (tile s A) (fun z => hit z x) = _
  have e : total (tile s A) (fun z => hit z x) =
      total A (fun b => hit (d := d+1) (s,b) x) :=
    map_sum A (fun b => (s,b)) _
  rw [e]
  exact total_scale A (fun b => hit b x.2) (s.hit x.1)

theorem join_tally (A B : List (Box d)) (x : Point d) :
    tally (A ++ B) x = tally A x + tally B x := join_sum A B (fun b => hit b x)

theorem dim_join {A B : List (Box d)} (a : Dims A) (b : Dims B) : Dims (A ++ B) := by
  intro z h
  rcases List.mem_append.mp h with t|t
  · exact a z t
  · exact b z t

theorem dim_lift {A : List (Box d)} (a : Dims A) (v : Fin 3) :
    Dims (tile (Side.one v) A) := by
  intro z h
  obtain ⟨b,m,rfl⟩ := List.mem_map.mp h
  obtain ⟨p,x,y,e⟩ := a b m
  refine ⟨p,(v,x),(v,y),fun t => ?_⟩
  change (Side.one v).hit t.1 * hit b t.2 =
    (Side.one v).hit t.1 * pin x t.2 + (Side.one v).hit t.1 * pin y t.2
  rw [e,Nat.mul_add]

theorem bridge (v : Fin 3) (p : Point d) :
    Rod (d := d+1) (Side.omitOne v,site p) := by
  have e (a : Fin 3) : ∃ i j : Fin 3, ∀ k,
      (Side.omitOne a).hit k = (Side.one i).hit k + (Side.one j).hit k := by
    revert a;decide
  obtain ⟨i,j,h⟩ := e v
  refine ⟨?_,(i,p),(j,p),fun t => ?_⟩
  · change pairs (site p) + 1 = 1
    rw [narrow]
  · change (Side.omitOne v).hit t.1 * pin p t.2 =
      (Side.one i).hit t.1 * pin p t.2 + (Side.one j).hit t.1 * pin p t.2
    rw [h,Nat.add_mul]

end Ternary.Murre
