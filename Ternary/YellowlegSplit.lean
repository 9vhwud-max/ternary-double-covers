import Ternary.YellowlegScalars

/-! Sum and difference decompositions for the binary Dirichlet form. -/
namespace Ternary.Yellowleg
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird Veery Warbler Lapwing
variable {d : Nat} {α β : Type}

abbrev Field (d : Nat) := G d → Bal

def addF (f g : Field d) : Field d := fun x => addB (f x) (g x)
def subF (f g : Field d) : Field d := fun x => subB (f x) (g x)
def cutF (f : Field (d+1)) (j : Bool) : Field d := fun x => f (j,x)
def level (f : Field d) := total (Lapwing.group d) (fun x => mag (f x))
def center (f : Field d) : Bal :=
  (total (Lapwing.group d) (fun x => (f x).1),
   total (Lapwing.group d) (fun x => (f x).2))

/-- Sum over directed edges of the squared differences. -/
def edges : {d : Nat} → Field d → Nat
  | 0,_ => 0
  | _+1,f => edges (cutF f false) + edges (cutF f true) +
      2 * level (subF (cutF f false) (cutF f true))

theorem para_level (f g : Field d) :
    level (addF f g) + level (subF f g) = 2*(level f + level g) := by
  unfold level addF subF
  rw [← total_plus]
  simp only [para,total_scale,total_plus]

theorem para_step (a b c e : Field d) :
    level (subF (addF a b) (addF c e)) + level (subF (subF a b) (subF c e)) =
      2*(level (subF a c) + level (subF b e)) := by
  unfold level addF subF
  rw [← total_plus]
  simp only [fold_diff,para_edge,total_plus,total_scale]

theorem para_edges (f g : Field d) :
    edges (addF f g) + edges (subF f g) = 2*(edges f + edges g) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have a := ih (cutF f false) (cutF g false)
    have b := ih (cutF f true) (cutF g true)
    have z := para_step (cutF f false) (cutF g false) (cutF f true) (cutF g true)
    have u (j : Bool) : cutF (addF f g) j = addF (cutF f j) (cutF g j) := rfl
    have v (j : Bool) : cutF (subF f g) j = subF (cutF f j) (cutF g j) := rfl
    simp only [edges]
    simp only [u,v]
    omega

def evenPart (f : Field (d+1)) := addF (cutF f false) (cutF f true)
def oddPart (f : Field (d+1)) := subF (cutF f false) (cutF f true)

theorem split_level (f : Field (d+1)) :
    2*level f = level (evenPart f) + level (oddPart f) := by
  rw [evenPart,oddPart,para_level]
  unfold level
  rw [fork]; rfl

theorem split_edges (f : Field (d+1)) :
    2*edges f = edges (evenPart f) + edges (oddPart f) + 4*level (oddPart f) := by
  rw [evenPart,oddPart,para_edges,edges]
  omega

theorem split_center (f : Field (d+1)) : center f = center (evenPart f) := by
  unfold center evenPart addF addB cutF
  rw [fork,fork]
  simp only [total_plus]

end Ternary.Yellowleg
