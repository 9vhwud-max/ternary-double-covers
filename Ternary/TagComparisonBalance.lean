import Ternary.TagPatternSurplus

/-! A saturated projection forces equality at the cap. -/
namespace Ternary.TagComparison
open Cycle Lift
set_option maxHeartbeats 7690000
set_option maxRecDepth 7696

open Rustywing (Hue)
open Waterjay (coord MatrixAt)
open Amberwing (tag)
open Snowjay (word)
open Marshjay (Colors)
open Bronzejay (Six Atlas)
open Stonjay (projection)
open Woodjay (Bias tilt tilt_mass)
open Dawnfinch (total)
open Grayjay (point)
open Copperjay (rowMass BalancedPair Criterion)
variable {d : Nat}

/-- All five cells of the synchronised projection must be present.
Extra cells cannot repair a violated balance constraint. -/
def SquarePlus (E : Hue → Hue → Prop) (a b : Hue) :=
  ∀ x y, (x=a ↔ y=b) → E x y

theorem exact_mass {E : Hue → Hue → Prop} {a b : Hue} {p q : Bias}
    (s : SquarePlus E a b) (h : BalancedPair p q E) :
    p.w a*q.M+q.w b*p.M = p.M*q.M := by
  have m := h (point a) (fun x => 1-point b x) (by
    intro u v t
    by_cases x : u=a <;> by_cases y : v=b
    · exact (t (s u v (by simp [x,y]))).elim
    · simp [point,x,y]
    · simp [point,x,y]
    · exact (t (s u v (by simp [x,y]))).elim)
  have e : total (rowMass q p)=(q.M : Int)*p.M := by
    rw [←tilt_mass q]
    simp only [total,rowMass,Int.add_mul]
  have f : total (fun x => rowMass q p x*(1-point b x))=
      total (rowMass q p)-total (fun x => rowMass q p x*point b x) := by
    simp only [total,Int.mul_sub,Int.mul_one]
    omega
  rw [Grayjay.column,f,Grayjay.column,e,Int.mul_comm (q.M : Int)] at m
  have w : rowMass p q a + rowMass q p b=(p.M : Int)*q.M := by omega
  simpa only [rowMass,tilt,←Int.natCast_mul,←Int.natCast_add,Int.ofNat_inj] using w

theorem positive (p : Bias) : 0<p.M := by
  have := p.pos 0
  have := p.sum
  omega

theorem left_tied (p q : Bias) (a b : Hue)
    (m : p.w a*q.M+q.w b*p.M = p.M*q.M) : 2*p.w a=p.M := by
  have f := Nat.mul_le_mul_right p.M (q.cap b)
  rw [Nat.mul_assoc,Nat.mul_comm q.M] at f
  have g := Nat.mul_le_mul_right q.M (p.cap a)
  rw [Nat.mul_assoc] at g
  apply Nat.eq_of_mul_eq_mul_right (positive q)
  rw [Nat.mul_assoc]
  omega

end Ternary.TagComparison
