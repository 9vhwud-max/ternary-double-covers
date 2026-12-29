import Ternary.ShortwingSquare

/-! All windows as four disjoint layers. -/
namespace Ternary.Coalcrest
open Lower Chart
set_option maxHeartbeats 3750000
set_option maxRecDepth 4096

open scoped Classical
open Torrentduck Shortwing
variable {d : Nat} {x : Window d} {s : Cut} {q : Window d}
def layer (u : Cut) (V : List (Window d)) : List (Window (d+1)) := V.map (fun y => (u,y))

def grid : (n : Nat) → List (Window n)
  | 0 => [()]
  | n+1 => layer none (grid n) ++ (layer (some 0) (grid n) ++
      (layer (some 1) (grid n) ++ layer (some 2) (grid n)))

theorem layer_mem (u v : Cut) (x : Window d) (V : List (Window d)) :
    (v,x) ∈ layer u V ↔ u=v ∧ x∈V := by
  constructor
  · intro h
    obtain ⟨y,m,e⟩ := List.mem_map.mp h
    exact ⟨congrArg Prod.fst e,(show y=x from congrArg Prod.snd e) ▸ m⟩
  rintro ⟨rfl,h⟩
  exact List.mem_map.mpr ⟨x,h,rfl⟩

theorem grid_mem (x : Window d) : x∈grid d := by
  induction d with
  | zero => exact .head _
  | succ d ih =>
    rw [grid]
    have p (u : Cut) (y : Window d) := (layer_mem u u y (grid d)).mpr ⟨rfl,ih y⟩
    obtain ⟨_|i,x⟩ := x
    · exact List.mem_append.mpr (.inl (p _ _))
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl (p _ _))))
    · exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inr (List.mem_append.mpr (.inl (p _ _))))))
    exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inr (List.mem_append.mpr (.inr (p _ _))))))

theorem layer_map {α : Type} (f : Window (d+1) → α) (u : Cut) (V : List (Window d)) :
    (layer u V).map f=V.map (fun x => f (u,x)) := by
  induction V with
  | nil => rfl
  | cons a V ih => exact congrArg (List.cons (f (u,a))) ih

end Ternary.Coalcrest
