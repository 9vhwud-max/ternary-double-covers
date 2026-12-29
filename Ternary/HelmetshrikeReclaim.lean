import Ternary.BrushfinchCost

/-! Restore masks after inserting the star section at a vacant physical letter. -/
namespace Ternary.Helmetshrike
open Lower Chart
set_option maxHeartbeats 4930000
set_option maxRecDepth 4936

open scoped Classical
open Chart.Step CometInd Coucal Ploverling
variable {d k : Nat} {a b c : Box d} {A B C L M : List (Box d)}
variable {s t u : Side} {v : Fin 3} {G : List (Box (d+1))}
open Duskywing
open Nightowl
variable {x y : Option (Fin 3)}
open Gouldian Active
open Parrotfinch
open Jackalhawk
open Crestedhawk
open Yellowcrown
variable {i : Fin (d+1)} {l m n r : Box (d+1)}

open Tuftbill
variable {w : Side} {f : Box d}
open Leaflove
open Halfcollar
open Rivertern
open Blackbun
open Yellowfront
open Oriolefinch
open Woodshrike
variable {j o : Fin 3} {N : List (Box d)}
open Malimbe
variable {D : Nat} {F : Box d → Box D}
open Brushfinch

theorem restrict_masks (Y : List (Box (d+1))) (j : Fin 3) :
    ∃ X : List (Box (d+1)), X.length≤Y.length ∧
      ∀ v p, tally X (v,p)=(Side.omitOne j).hit v*tally Y (v,p) := by
  induction Y with
  | nil => exact ⟨[],Nat.le_refl _,by simp [tally]⟩
  | cons b Y ih =>
    obtain ⟨V,e,m⟩ := ih
    let r : Box (d+1) := (.omitOne j,b.2)
    obtain ⟨W,u,g⟩ := row_cells r [b]
    have t : W.length≤1 := by
      rw [u,total_cons,adj]
      change (if live r b then 1 else 0)+0≤1
      split <;> decide
    refine ⟨W++V,by rw [List.length_append,List.length_cons];omega,fun v p => ?_⟩
    have q : tally W (v,p)=(Side.omitOne j).hit v*hit b (v,p) := by
      apply (g (v,p)).trans
      change (Side.omitOne j).hit v*hit b.2 p*(b.1.hit v*hit b.2 p)=
        (Side.omitOne j).hit v*(b.1.hit v*hit b.2 p)
      rw [Nat.mul_assoc,Nat.mul_left_comm (hit b.2 p),box_self]
    have w : tally (W++V) (v,p)=tally W (v,p)+tally V (v,p) :=
      Ploverling.plus W V (fun b => hit b (v,p))
    rw [w,q,m,←Nat.mul_add]
    rfl

/-- With a vacant letter j this replaces a singleton by its union with j. -/
def fillSide (j : Fin 3) : Side → Side
  | .one i => .omitOne (0-i-j)
  | .omitOne i => .omitOne i

def fill (j : Fin 3) (b : Box (d+1)) : Box (d+1) := (fillSide j b.1,b.2)

theorem side_rules (j v : Fin 3) (s : Side) (p : port s (some j)=false) :
    (fillSide j s).hit j=val s none ∧
    (v≠j → (fillSide j s).hit v=s.hit v) ∧ s.hit j=0 := by
  cases s <;> rename_i i <;> revert i j v <;> decide +kernel

theorem fill_pull (e : orders G (some j)=0) : Pullback G (fill j) := by
  intro Y
  obtain ⟨X,u,g⟩ := restrict_masks Y j
  refine ⟨X,u,?_⟩
  rintro ⟨v,p⟩
  by_cases z : v=j
  · subst v
    refine .inl ⟨by rw [g];simp [Side.hit],fun b t => ?_⟩
    change b.1.hit j*hit b.2 p=0
    rw [(side_rules j j _ (void_at e t)).2.2,Nat.zero_mul]
  refine .inr ⟨(v,p),by rw [g];simp [Side.hit,z],fun b t => ?_⟩
  change b.1.hit v*hit b.2 p=(fillSide j b.1).hit v*hit b.2 p
  rw [(side_rules j v _ (void_at e t)).2.1 z]

end Ternary.Helmetshrike
