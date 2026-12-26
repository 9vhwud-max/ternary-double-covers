import Ternary.FulmarUnion

/-! Group arbitrary point tails without an ordering assumption. -/
namespace Ternary.Fulmar
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore
variable {j d : Nat} {L : List (Box j)} {c : Window j}

open scoped Classical

/-- The tail of an ordinary box is a point. No agreement of its
letters with the tails of other ordinary boxes is required. -/
def Uniform (j d : Nat) (B : List (Box (d+j))) :=
  ∀ b∈B, AllPair (separate d j b).1 ∧
    ∃ t, ∀ y, hit (separate d j b).2 y = if y=t then 1 else 0

def bin (j : Nat) (t : Point d) (B : List (Box (d+j))) :=
  (B.filter fun b => hit (separate d j b).2 t == 1).map fun b => (separate d j b).1

def away (j : Nat) (t : Point d) (B : List (Box (d+j))) :=
  B.filter fun b => !(hit (separate d j b).2 t == 1)

variable {B : List (Box (d+j))}

theorem counts (t : Point d) (B : List (Box (d+j))) :
    (bin j t B).length+(away j t B).length = B.length := by
  simp only [bin,List.length_map,away]
  induction B with
  | nil => rfl
  | cons b B ih =>
    by_cases e : hit (separate d j b).2 t=1 <;>
      simp [e] <;> omega

theorem bin_pure (hu : Uniform j d B) (t : Point d) : Pure (bin j t B) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact (hu b (List.mem_filter.mp hb).1).1

theorem away_uniform (hu : Uniform j d B) (t : Point d) :
    Uniform j d (away j t B) :=
  fun b hb => hu b (List.mem_filter.mp hb).1

theorem unmerge {α : Type} (j d : Nat) (z : Word α (d+j)) :
    ∃ x : Word α j, ∃ y : Word α d, z=merge x y := by
  induction j with
  | zero => exact ⟨(),z,rfl⟩
  | succ n ih =>
    obtain ⟨x,y,e⟩ := ih z.2
    exact ⟨(z.1,x),y,congrArg (fun u => (z.1,u)) e⟩

end Ternary.Fulmar
