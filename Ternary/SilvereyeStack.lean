import Ternary.HillmynaGap
import Ternary.KittiwakeBound

/-! Nested positions with three letters, in order of insertion. -/
namespace Ternary.Silvereye
open Lower Chart
set_option maxHeartbeats 2730000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Kittiwake
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {C : List (Ticket d)} {P Q : Ticket d} {S : Fin d → Prop}
  {D : List (Ticket (d+1))} {i : Fin (d+1)}

def Letters (p : Cut → Prop) := ∀ u, p u ↔ u≠none

def Ordinary (P : Ticket d) := ∀ j, width (P j)≤2 ∨ Letters (P j)

def Above (P Q : Ticket d) := ∀ j, width (Q j)≤2 ∨ Letters (P j)

/-- Newest first. Each side of width three consists of the three
letters, and it remains such a side in every more recent ticket. -/
def Stack : List (Ticket d) → Prop
  | [] => True
  | P::C => Ordinary P ∧ (∀ Q∈C, Above P Q) ∧ Stack C

theorem letters_price {p : Cut → Prop} (h : Letters p) : width p=3 := by
  unfold Letters at h
  simp [Kittiwake.width,Greylag.four,h]

theorem usual_price (h : Ordinary P) (j : Fin d) : width (P j)≤3 := by
  rcases h j with e|e
  · omega
  exact Nat.le_of_eq (letters_price e)

theorem exact_route (P : Ticket (d+1)) (D : List (Ticket (d+1))) (i : Fin (d+1)) (u : Cut) :
    route (P::D) i u = if P i u then dropAt i P :: route D i u else route D i u := by
  by_cases h : P i u <;> simp [Kittiwake.route,h]

theorem stack_route (h : Stack D) (i : Fin (d+1)) (u : Cut) : Stack (route D i u) := by
  induction D with
  | nil => trivial
  | cons P D ih =>
    rw [exact_route]
    split
    · refine ⟨fun j => h.1 _,?_,ih h.2.2⟩
      intro Q hQ j
      obtain ⟨V,hV,_,rfl⟩ := on_route.mp hQ
      exact h.2.1 V hV _
    exact ih h.2.2

def points (d : Nat) : Ticket d := fun _ u => u≠none

theorem new_points (h : Stack C) : Stack (points d :: C) :=
  ⟨fun _ => .inr (fun _ => Iff.rfl),fun _ _ _ => .inr (fun _ => Iff.rfl),h⟩

end Ternary.Silvereye
