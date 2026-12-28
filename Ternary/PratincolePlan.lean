import Ternary.PratincoleMarks

/-! Star allocations depend on the previously visited branches. -/
namespace Ternary.Pratincole
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}


/-- A star may sponsor a suffix only at its actual prefix. -/
def Plan : Nat → Type
  | 0 => Unit
  | d+1 => Region d × (Cut → Plan d)

def route : {d : Nat} → Plan d → Window d → Prop
  | 0, _, _ => False
  | _d+1, (Z,p), (u,w) => (u=none ∧ Z w) ∨ route (p u) w

noncomputable def within : {d : Nat} → List (List (Box d)) → Plan d → Prop
  | 0, _, _ => True
  | _d+1, V, (Z,p) =>
    2*groups V+bill Z ≤ Greylag.four (fun u => groups (descend u V))+1 ∧
      ∀ u, within (descend u V) (p u)

def Seen (A : List (List (Box j))) (M : List (Box j)) (w : Window j) :=
  (∃ C∈A, total C (mark w)≠0) ∨ total M (mark w)≠0

def invoice (R : Region (j+1)) (Z : Region j) (u : Cut) : Region j :=
  fun w => R (u,w) ∨ (u=none ∧ Z w)

theorem receipt (R : Region (j+1)) (Z : Region j) :
    Greylag.four (fun u => bill (invoice R Z u)) ≤ 2*bill R+bill Z := by
  have ha := add (Y:=fun w => R (none,w)) (Z:=Z)
  have hu := up R
  have hs (v : Fin 3) : invoice R Z (some v) = (fun w => R (some v,w)) := by
    funext w; simp [invoice]
  have hn : invoice R Z none = (fun w => R (none,w) ∨ Z w) := by
    funext w; simp [invoice]
  simp only [Greylag.four,hs,hn] at hu ⊢
  refine Nat.le_trans ?_ (Nat.add_le_add_right hu _)
  rw [Nat.add_assoc _ _ (bill Z)]
  exact Nat.add_le_add_left ha _

theorem seen_child {u : Cut} {w : Window j} (h : Seen V P (u,w)) :
    Seen (descend u V) (crop u P) w := by
  rcases h with ⟨C,hc,hh⟩|hm
  · rw [mark_crop] at hh
    exact .inl ⟨crop u C,List.mem_map.mpr ⟨C,hc,rfl⟩,hh⟩
  rw [mark_crop] at hm
  exact .inr hm

end Ternary.Pratincole
