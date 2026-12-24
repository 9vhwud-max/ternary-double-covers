import Ternary.WagtailShift

/-! Consequences at low ranks. At the even-dimensional boundary, equality localizes every triple. -/
namespace Ternary.Wagtail
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis
variable {f : Fin d → Fin d}

theorem equality_extra (hd : 4 ≤ d) (ev : d%2=0) (h : Double L)
    (a : C L 0=0) (b : C L 1=3) (c : C L 2+1=2*d) (e : 5*d*(d-2)=6*C L 3) :
    5*sumT (extra L) = 6*C L 3 := by
  obtain ⟨s,y,r⟩ := star h a b
  obtain ⟨o,H⟩ := getHub h a b y r
  obtain ⟨f,F⟩ := routing H
  have q := exceptional hd H F
  have t := odd_room H F (by omega) (by omega)
  have x : 12*(d-1)*(2*d+1) + 6*d = 6*(d+2)*C L 2 + 12*(d*(d-2)) := by
    have z : d-1+1 = d := by omega
    have w : d-2+2 = d := by omega
    grind
  have g := monoT (F:=fun i j k => 5*extra L i j k) (G:=size3 L) (extra_cost L)
  rw [Myrtle.mulT,size_total] at g
  rw [Nat.mul_assoc 5] at e
  omega

theorem every_extra (e : 5*sumT (extra L) = 6*C L 3) (D : Distinct i j k)
    (t : 0<count L i j k) : Five L i j k := by
  let R (i j k) := size3 L i j k - 5*extra L i j k
  have a : 0 = sumT R := by
    have z (i j k) : R i j k + 5*extra L i j k = size3 L i j k :=
      Nat.sub_add_cancel (extra_cost L i j k)
    have g := congrArg sumT (funext fun i => funext fun j => funext (z i j))
    rw [Myrtle.addT,Myrtle.mulT,size_total,e] at g
    omega
  have p : R i j k ≤ sumT R :=
    Nat.le_trans (sumI_ge (R i j) k) (Nat.le_trans (sumI_ge (fun j => sumI (R i j)) j)
      (sumI_ge (fun i => sumI (fun j => sumI (R i j))) i))
  by_cases h : Five L i j k
  · exact h
  rw [← a] at p
  unfold R size3 extra at p
  unfold Distinct at D
  rw [ite_eq_left D,ite_eq_right h] at p; omega

theorem six_equal {L : List (Box 6)} (h : Double L)
    (a : C L 0=0) (b : C L 1=3) (c : C L 2=11) (t : C L 3=20) :
    ∀ i j k, Distinct i j k → 0<count L i j k → Five L i j k :=
  fun _ _ _ => every_extra (equality_extra (by decide) (by decide) h a b (by omega) (by omega))

theorem nine {L : List (Box 9)} (h : Double L) (a : C L 0=0) (b : C L 1=3) :
    (C L 2=18 → 45 ≤ C L 3) ∧ (C L 2=20 → 36 ≤ C L 3) ∧
    (C L 2=22 → 27 ≤ C L 3) := by
  have u := arbitrary (by decide) h a b
  have t := low_residue h
  rw [a,b] at t
  omega

end Ternary.Wagtail
