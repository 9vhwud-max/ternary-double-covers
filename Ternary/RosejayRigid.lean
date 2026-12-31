import Ternary.FawnjayPartners

/-! A contrast read using two different tag tests cannot depend on the coordinate. -/
namespace Ternary.Rosejay
open Cycle Lift
set_option maxHeartbeats 7110000
set_option maxRecDepth 7116

open Rustywing (Hue)
open Marshjay
variable {d : Nat}
open Larkjay
open Fernjay
open Rainjay
open Reedjay
variable {k : Nat}
open Juniperjay
open Skyjay
open Fawnjay

def Varies (W : Labels d) := ∀ i t, ∃ u, W u i≠W t i

theorem third (a b : Hue) : ∃ c : Hue, c≠a ∧ c≠b := by
  revert a b
  decide

theorem force (g : Hue → Int) (a b : Hue) (n : a≠b)
    (p : ∀ u v, u≠a → v≠a → g u=g v)
    (q : ∀ u v, u≠b → v≠b → g u=g v) (x y : Hue) : g x=g y := by
  obtain ⟨c,r,s⟩ := third a b
  have h (z : Hue) : g z=g c := by
    by_cases t : z=a
    · subst z; exact q _ _ n s
    exact p _ _ t r
  exact (h x).trans (h y).symm

theorem same_bit (W : Labels d) (g : Ledger d) (i j : Fin d)
    (t : Slot) (x : Colors d) (l : Fin d) {a b : Hue}
    (u : a≠W t l) (v : b≠W t l) :
    impact W g i j (put x l a) t=impact W g i j (put x l b) t := by
  simp only [impact,see_edit,u,v,decide_false]

theorem fixed {W : Labels d} {g : Ledger d} {e : Colors d} {i j : Fin d}
    {t : Slot} (h : Covers W g k) (r : Sparse W e) (q : Interaction W g e t i j)
    (v : Varies W) (x y : Colors d) : impact W g i j x t=impact W g i j y t := by
  apply everywhere (fun z => impact W g i j z t) _ x y
  intro l z a b
  obtain ⟨u,w⟩ := v l t
  have f : u≠t := by intro eq; subst u; exact w rfl
  apply force (fun c => impact W g i j (put z l c) t) (W t l) (W u l) (Ne.symm w)
  · exact fun _ _ m n => same_bit W g i j t z l m n
  intro c p m n
  have k1 := linked h r q (put z l c) f
  have k2 := linked h r q (put z l p) f
  have l1 := same_bit W g i j u z l m n
  omega

end Ternary.Rosejay
