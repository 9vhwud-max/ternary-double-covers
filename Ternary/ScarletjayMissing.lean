import Ternary.CometjayCriterion

/-! Recover any complementary tariff from a missing tag. -/
namespace Ternary.Scarletjay
open Cycle Lift
set_option maxHeartbeats 7460000
set_option maxRecDepth 7466

open Rustywing (Hue)
open Amberwing (tag)
open Dawnfinch (sign dot total)
open Waterjay (coord MatrixAt)
open Larkjay (put self other same twice swap)
open Greenjay (Weights values mulAll rest rest_eq)
open Reedfin (Tariff outside weight Vanishes)
open Tanglejay (Fair)
variable {d k : Nat}

/-- Interpret a tariff by point weights away from one unused tag. -/
def code (f : Side → Int) (m : Int) (g a : Hue) :=
  if a=g then f (.one g)+m-total (fun t => f (.one t)) else f (.one a)

theorem mass (f : Side → Int) (m : Int) (g : Hue) : total (code f m g)=m := by
  rcases Woodjay.letters g with rfl|rfl|rfl <;> simp [code,total] <;> omega

theorem apart (z : Hue → Int) (a : Hue) :
    dot z (.one a)=z a ∧ dot z (.omitOne a)=total z-z a := by
  rcases Woodjay.letters a with rfl|rfl|rfl <;> simp [dot,total,Side.hit] <;> omega

theorem interpret {f : Side → Int} {m : Int} (p : ∀ a, f (.one a)+f (.omitOne a)=m)
    (g : Hue) (s : Side) (n : tag s≠g) : dot (code f m g) s=f s := by
  cases s with
  | one a =>
    change a≠g at n
    rw [(apart _ _).1,code,ite_eq_right n]
  | omitOne a =>
    change a≠g at n
    rw [(apart _ _).2,mass,code,ite_eq_right n]
    have t := p a
    omega

theorem realize (f : Side → Int) (h : Fair f) (g : Hue) :
    ∃ z : Hue → Int, ∀ s, tag s≠g → dot z s=f s := by
  obtain ⟨m,p⟩ := h
  exact ⟨code f m g,interpret p g⟩

end Ternary.Scarletjay
