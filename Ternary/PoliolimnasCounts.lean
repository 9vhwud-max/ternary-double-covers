import Ternary.ScopsRich

/-! Ternary sums for the price on a single-star face. -/
namespace Ternary.Poliolimnas
open Lower Chart
set_option maxHeartbeats 2830000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Littleauk
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
abbrev Ltr := Fin 3
abbrev Mat := Ltr → Ltr → Nat
abbrev Cube := Ltr → Ltr → Ltr → Nat

def tri (f : Ltr → Nat) := f 0+f 1+f 2
def sq (f : Mat) := tri (fun i => tri (f i))
def box (f : Cube) := tri (fun i => sq (f i))

theorem add3 (f g : Ltr → Nat) : tri (fun i => f i+g i)=tri f+tri g := by
  simp only [tri];omega

theorem mul3 (a : Nat) (f : Ltr → Nat) : tri (fun i => a*f i)=a*tri f := by
  simp only [tri,Nat.mul_add]

theorem le3 {f g : Ltr → Nat} (t : ∀ i, f i≤g i) : tri f≤tri g :=
  Nat.add_le_add (Nat.add_le_add (t _) (t _)) (t _)

theorem flip3 (f : Mat) : tri (fun i => tri (f i))=tri (fun j => tri (fun i => f i j)) := by
  simp only [tri];omega

theorem sq_le {f g : Mat} (t : ∀ i j, f i j≤g i j) : sq f≤sq g :=
  le3 fun i => le3 (t i)

theorem sq_add (f g : Mat) : sq (fun i j => f i j + g i j)=sq f+sq g := by
  simp only [sq,add3]

theorem sq_mul (a : Nat) (f : Mat) : sq (fun i j => a*f i j)=a*sq f := by
  simp only [sq,mul3]

theorem sq_flip (f : Mat) : sq (fun i j => f j i)=sq f := (flip3 f).symm

theorem box_front (f : Cube) :
    sq (fun j k => tri (fun i => f i j k))=box f := by
  simp only [sq,box,tri];omega

theorem box_middle (f : Cube) :
    sq (fun i k => tri (fun j => f i j k))=box f := by
  simp only [sq,box,tri];omega

def high (x : Nat) := if 2≤x then 1 else 0
def line (f : Ltr → Nat) := if 2≤f 0 ∧ 2≤f 1 ∧ 2≤f 2 then 1 else 0

theorem unit_high (x : Nat) : high x≤1 := by unfold high;split <;> decide

theorem unit_line (f : Ltr → Nat) : line f≤1 := by unfold line;split <;> decide

theorem marked (f : Ltr → Nat) (h : ∀ i, 2≤f i) : line f=1 :=
  ite_eq_left ⟨h _,h _,h _⟩

theorem under (f : Ltr → Nat) (i : Ltr) : line f≤high (f i) := by
  unfold line high
  rcases (show i=0 ∨ i=1 ∨ i=2 by revert i;decide) with rfl|rfl|rfl <;> grind

end Ternary.Poliolimnas
