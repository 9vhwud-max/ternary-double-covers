import Ternary.ScarletjayExterior

/-! Distribute a list sum over its nine projected cells. -/
namespace Ternary.Swiftjay
open Cycle Lift
set_option maxHeartbeats 7470000
set_option maxRecDepth 7476

open Rustywing (Hue)
open Amberwing (tag)
open Dawnfinch (sign dot total)
open Waterjay (coord MatrixAt)
open Larkjay (put self other same twice swap)
open Greenjay (Weights values mulAll rest rest_eq)
open Reedfin (Tariff outside weight Vanishes)
open Tanglejay (Fair)
variable {d k : Nat}
open Scarletjay (Omits interpolate missing)

def spot (i j : Fin d) (b : Box d) : Hue × Hue :=
  (tag (coord b i), tag (coord b j))

def cell (L : List (Box d)) (i j : Fin d) (x y : Hue) (b : Box d) :=
  b∈L ∧ spot i j b=(x,y)

def bucket (L : List (Box d)) (i j : Fin d) (x y : Hue) (f : Box d → Int) :=
  (L.map (fun b => if spot i j b=(x,y) then f b else 0)).sum

theorem restrict (L : List (Box d)) (i j : Fin d) (x y : Hue) (f g : Box d → Int)
    (h : ∀ b, cell L i j x y b → f b=g b) :
    bucket L i j x y f=bucket L i j x y g := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro b t
  by_cases r : spot i j b=(x,y)
  · simp only [r,ite_true,h b ⟨t,r⟩]
  simp only [ite_eq_right r]

theorem read (x y : Hue) (p : Int) :
    total (fun a => total (fun b => if (x,y)=(a,b) then p else 0))=p := by
  rcases Woodjay.letters x with rfl|rfl|rfl <;> rcases Woodjay.letters y with rfl|rfl|rfl <;>
    simp [total]

theorem all (L : List (Box d)) (i j : Fin d) (f : Box d → Int) :
    total (fun a => total (fun b => bucket L i j a b f))=(L.map f).sum := by
  let g := fun x y (c : Box d) => if spot i j c=(x,y) then f c else 0
  have h (x : Hue) := Inkbird.through L (g x)
  have e := Inkbird.through L (fun x c => total (fun y => g x y c))
  simp only [h] at e
  have p : (fun c => total (fun x => total (fun y => g x y c)))=f := by
    funext c
    exact read (tag (coord c i)) (tag (coord c j)) (f c)
  rw [p] at e
  exact e.symm

end Ternary.Swiftjay
