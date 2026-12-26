import Ternary.KittiwakeIssue

/-! Allow the next rectangles and coordinate to depend on the cuts so far. -/
namespace Ternary.Kittiwake
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}


/-- If all axes are pure, all point exceptions can be merged. -/
def Finish (A : List (Box d)) (C : List (Ticket d)) :=
  (∀ j, ¬ Solo A j) ∧ ∀ P∈C, ∀ j, ¬P j none

def Repairs (L U : List (Box (d+1))) (i : Fin (d+1)) (F : List (Ticket d)) :=
  ∀ x, Paid L U (KiteFace.star i x) → ¬ Paid (singles L i) (singles U i) x →
    ∃ P∈F, passes P x

def Fee (L : List (Box (d+1))) (C : List (Ticket (d+1))) (i : Fin (d+1))
    (F : List (Ticket d)) :=
  2*live L + total C (fun P => width (P i)) + F.length ≤ reach L i + 2*C.length + 1

/-- A certificate may choose a different cut in every child and may
replace the lost tests by any number of new rectangles within budget. -/
def Tree : {d : Nat} → List (Box d) → List (Box d) → List (Ticket d) → Prop
  | 0, _, _, _ => True
  | _+1, L, U, C => Finish L C ∨ ∃ i F, Repairs L U i F ∧ Fee L C i F ∧
      (∀ v, Tree (restrictList L i v) (restrictList U i v) (route C i (some v))) ∧
      Tree (singles L i) (singles U i) (F ++ route C i none)

theorem finish (p : FlareCut.Balanced A) {C : List (Ticket d)}
    (z : Finish A C) (h : Financed A M C) : Enough A M C.length := by
  have c : CheckAt A M (live C) := by
    intro x hx
    rcases h x with v|⟨P,b,g⟩
    · exact v
    rcases hx with v|⟨j,e⟩
    · have := List.length_pos_of_mem b
      unfold live at v
      split at v <;> omega
    exact (z.2 _ b j (e ▸ g j)).elim
  have y := (Hoopoe.all_levels d).basic A M p (fun i a => (z.1 i a).elim) (live C)
    (by unfold live;split <;> decide) c
  have t : live C ≤ C.length := by unfold live;split <;> omega
  unfold Enough at *;omega

theorem letter_funded {C : List (Ticket (d+1))} (h : Financed L U C) (i : Fin (d+1))
    (v : Fin 3) : Financed (restrictList L i v) (restrictList U i v) (route C i (some v)) := by
  intro w
  exact (h (extendAt w i (some v))).imp (pay_fixed _ _ _ _ _) relay

theorem free_funded {C : List (Ticket (d+1))} {i : Fin (d+1)} {F : List (Ticket d)}
    (h : Financed L U C) (r : Repairs L U i F) :
    Financed (singles L i) (singles U i) (F ++ route C i none) := by
  intro w
  apply Classical.or_iff_not_imp_left.mpr
  intro b
  rcases h (KiteFace.star i w) with y|y
  · obtain ⟨P,m,g⟩ := r w y b
    exact ⟨P,List.mem_append_left _ m,g⟩
  obtain ⟨P,m,g⟩ := relay (i:=i) (u:=none) y
  exact ⟨P,List.mem_append_right _ m,g⟩

end Ternary.Kittiwake
