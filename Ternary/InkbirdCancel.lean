import Ternary.InkbirdRows

/-! A two-column contrast cancels with arbitrary signed exterior weights. -/
namespace Ternary.Inkbird
open Cycle Lift
set_option maxHeartbeats 7180000
set_option maxRecDepth 7186

open Rustywing (Hue)
open Amberwing (tag)
open Dawnfinch (sign dot total)
open Waterjay (coord)
open Marshjay Larkjay
variable {d k : Nat}
open Greenjay

theorem collect (z : Weights d) (b : Box d) {i j : Fin d} (n : i≠j)
    (Q : Square) (m : Margins Q) :
    total (fun a => mulAll (values (row z i j Q a) b))=
      entry Q (coord b i) (coord b j) * rest i j (values z b) := by
  rw [←two_sides _ m]
  simp only [total,row_value _ _ n _ _ m,Int.add_mul]

theorem through {α : Type} (L : List α) (f : Hue → α → Int) :
    (L.map (fun b => total fun a => f a b)).sum=total (fun a => (L.map (f a)).sum) := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    rw [List.map_cons,List.sum_cons,ih]
    simp only [total,List.map_cons,List.sum_cons]
    omega

theorem cancel (L : List (Box d)) (h : ∀ x, tally L x=k)
    (z : Weights d) {i j : Fin d} (n : i≠j) (Q : Square) (m : Margins Q) :
    (L.map (fun b => entry Q (coord b i) (coord b j) * rest i j (values z b))).sum=0 := by
  have p (a : Hue) : total (row z i j Q a j)=0 := by
    rw [row,other _ _ (Ne.symm n),self]
    exact m.1 _
  have v := through L (fun a b => mulAll (values (row z i j Q a) b))
  simp only [collect _ _ n Q m] at v
  simp only [total,balanced_sum L h _ j (p _)] at v
  exact v

end Ternary.Inkbird
