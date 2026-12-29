import Ternary.GreylarkSteps

/-! Robust pressure transversals and the two possible orders of selection. -/
namespace Ternary.Greylark
open Lower Chart
set_option maxHeartbeats 3520000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
open Treecreeper
variable {X : Path (Fin d)} {j : Fin (d+1)} {u : Cut}
open Broadbill Fernbird
open Weka
variable {i : Fin d} {x : Window d}
open Browncreeper
variable {D Q : List (Box d)} {J K : List (Fin d)} {q r : Nat}
open Goosander Pintail
theorem scale (s : 7≤d) : 2^d=128*2^(d-7) := by
  calc 2^d = 2^(7+(d-7)) := by rw [show 7+(d-7)=d by omega]
       _ = _ := by rw [Nat.pow_add]

theorem survives (h : Double A) (s : 8≤d) (z : A.length≤2^d)
    (a : 256*(D.length+(d-7)*q)<5*2^d) :
    ∃ J : List (Fin d), J.Nodup ∧ J.length=8 ∧ Isolates A D q J := by
  have l : q≤(d-7)*q := by
    simpa using Nat.mul_le_mul_right q (show 1≤d-7 by omega)
  rw [scale (by omega)] at a z
  exact eight_fixed (of_double h) (by omega) (by omega) (by omega)

theorem before (h : Double A) (s : 8≤d) (z : A.length≤2^d)
    (a : 256*((d-7)*q)<5*2^d) :
    ∃ J : List (Fin d), J.Nodup ∧ J.length=8 ∧ Isolates A [] q J :=
  survives h s z (by simpa using a)

theorem after (h : Double A) (s : 7≤d)
    (a : 128*(A.length+2*D.length)<133*2^d) :
    ∃ J : List (Fin d), J.Nodup ∧ J.length=8 ∧ Isolates A D 0 J := by
  rw [scale s] at a
  exact eight_fixed (of_double h) s (by simp only [Nat.mul_zero];omega) (by simp)

theorem missed (h : Double A) (s : 7≤d)
    (a : 128*(A.length+2*D.length)<133*2^d) (t : J.length≤7) :
    ∃ x, Active.count A x=0 ∧ Active.count D x=0 ∧ ∀ i∈J, ¬Pressure A i x := by
  apply Classical.byContradiction
  intro v
  have w : Meets A D J := by
    intro x g y
    apply Classical.byContradiction
    intro b
    exact v ⟨x,g,y,fun i m p => b ⟨i,m,p⟩⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le s
  have j : 133*2^k≤A.length+2*D.length :=
    pressure_price (k:=k) (by decide : 7≤8) t (of_double h).balanced w
  rw [Nat.pow_add] at a
  rw [show 2^7=128 by decide] at a
  omega

end Ternary.Greylark
