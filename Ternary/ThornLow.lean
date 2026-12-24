import Ternary.ThornTips

/-! Read the two price inequalities on residual axes. -/
namespace Ternary.Thorn
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar Quill
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096


variable {L : List (Box 5)} {v : Fin 3}

theorem row0 (h : Double L) (a : C L 0=0) (i : Xi L 3=0) (j : Xi L 4=0)
    (x : Xij L 0 3=0) (y : Xij L 0 4=0) :
    cash (Xi L 0) (Xi L 1) (Xi L 2) (Xij L 0 1) (Xij L 0 2) := by
  have t := row_price h 0
  change 6 ≤ C L 0+2*Xi L 0+2*(tariff L 0 0+(tariff L 0 1+
    (tariff L 0 2+(tariff L 0 3+(tariff L 0 4+0))))) at t
  simp only [tariff,a,i,j,x,y,show (0 : Fin 5) ≠ 1 by decide,
    show (0 : Fin 5) ≠ 2 by decide,show (0 : Fin 5) ≠ 3 by decide,
    show (0 : Fin 5) ≠ 4 by decide,ite_false,ite_true] at t
  rw [show room 0 (Xi L 0) 0 0=0 by rfl] at t
  unfold cash; omega

theorem row1 (h : Double L) (a : C L 0=0) (i : Xi L 3=0) (j : Xi L 4=0)
    (x : Xij L 1 3=0) (y : Xij L 1 4=0) :
    cash (Xi L 1) (Xi L 0) (Xi L 2) (Xij L 0 1) (Xij L 1 2) := by
  have t := row_price h 1
  change 6 ≤ C L 0+2*Xi L 1+2*(tariff L 1 0+(tariff L 1 1+
    (tariff L 1 2+(tariff L 1 3+(tariff L 1 4+0))))) at t
  simp only [tariff,a,i,j,x,y,Xij_symm L 1 0,show (1 : Fin 5) ≠ 0 by decide,
    show (1 : Fin 5) ≠ 2 by decide,show (1 : Fin 5) ≠ 3 by decide,
    show (1 : Fin 5) ≠ 4 by decide,ite_false,ite_true] at t
  rw [show room 0 (Xi L 1) 0 0=0 by rfl] at t
  unfold cash; omega

end Ternary.Thorn
