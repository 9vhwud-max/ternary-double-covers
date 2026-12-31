import Ternary.PinejayRoute

/-! Zero margins annihilate all differences of vertex potentials. -/
namespace Ternary.Stonjay
open Cycle Lift
set_option maxHeartbeats 7250000
set_option maxRecDepth 7256

open Rustywing (Hue)
open Amberwing (tag)
open Dawnfinch (sign dot total)
open Waterjay (coord)
open Marshjay Larkjay
variable {d k : Nat}
open Greenjay
open Inkbird (Square Margins)
open Amberjay
open Windjay Fernjay
open Dustjay
open Cloudjay
open Mossjay
open Pinejay

def weight (a : Bool) : Int := if a then 1 else 0

def pairSum (Q : Square) (A B : Hue → Bool) : Int :=
  total fun u => total fun v => Q u v*(weight (A u)-weight (B v))

theorem exchange (Q : Square) :
    total (fun u => total (Q u))=total (fun v => total fun u => Q u v) := by
  simp only [total]
  omega

theorem orthogonal (Q : Square) (m : Margins Q) (A B : Hue → Bool) :
    pairSum Q A B=0 := by
  have l (u : Hue) : total (fun v => Q u v*weight (A u))=0 := by
    change Q u 0 * _+Q u 1 * _+Q u 2 * _ = _
    rw [←Int.add_mul,←Int.add_mul,show Q u 0+Q u 1+Q u 2=0 from m.1 u,Int.zero_mul]
  have r (v : Hue) : total (fun u => Q u v*weight (B v))=0 := by
    change Q 0 v * _+Q 1 v * _+Q 2 v * _ = _
    rw [←Int.add_mul,←Int.add_mul,show Q 0 v+Q 1 v+Q 2 v=0 from m.2 v,Int.zero_mul]
  have h := exchange (fun u v => Q u v*weight (B v))
  have z := congrArg total (funext l)
  have e := congrArg total (funext r)
  simp only [pairSum,total,Int.mul_sub] at h z e ⊢
  omega

theorem just_one (a : Hue) (f : Hue → Int) :
    total (fun v => if v=a then f v else 0)=f a := by
  have h : a=0 ∨ a=1 ∨ a=2 := by revert a; decide
  rcases h with rfl|rfl|rfl <;> simp [total]

theorem pairing (a b : Hue) (A B : Hue → Bool) :
    pairSum (mark a b) A B=weight (A a)-weight (B b) := by
  have s (u : Hue) :
      total (fun v => mark a b u v*(weight (A u)-weight (B v)))=
      if u=a then weight (A u)-weight (B b) else 0 := by
    by_cases p : u=a
    · have t := just_one b (fun v => weight (A u)-weight (B v))
      rw [ite_eq_left p]
      refine Eq.trans ?_ t
      apply congrArg total
      funext v
      by_cases q : v=b <;> simp [mark,p,q]
    simp [mark,p,total]
  rw [pairSum]
  simp only [s]
  exact just_one a (fun u => weight (A u)-weight (B b))

end Ternary.Stonjay
