import Ternary.GreaterwingIntegrate

/-! The exact variance identity on the extension masses of one line. -/
namespace Ternary.Alula
open Lower Chart
set_option maxHeartbeats 6320000
set_option maxRecDepth 6326

open Plover Heron Pine Auk Eider Dotterel Flamingo Gallinule
open Blackcap Cassowary Dunnock Hoatzin
open Skua hiding fund
open Stiltfinch Dovelet Bricktail Tricolour Batbird

variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
  {i j k : Fin d} {x y z : Ink}
open Bobwhite
open Greaterwing

/-- Centring at twenty lets the identity run over natural numbers. -/
theorem dispersion {α : Type} (U : List α) (x : α → Nat) :
    total U (fun i => total U (fun j => sqGap (x i) (x j)))+
      2*sqGap (total U x) (20*U.length) =
    2*U.length*total U (fun i => sqGap (x i) 20) := by
  have a := equal_on U fun i _ => equal_on U fun j _ => sqGap_expand (x i) (x j)
  have b := equal_on U fun i _ => sqGap_expand (x i) 20
  have c := sqGap_expand (total U x) (20*U.length)
  simp only [total_plus,total_const,total_scale,scale_back] at a b
  have t := congrArg (fun z => 2*U.length*z) b
  grind

def residue {α : Type} (U : List α) (r : Nat) (M : α → Nat) :=
  tariff r*sqGap (total U (fun j => tagLine r (M j))) (20*U.length)

theorem balance_line {α : Type} (U : List α) (r : Nat) (M : α → Nat) :
    total U (fun i => total U (fun j => Stiltfinch.spread r (M i) (M j)))+
      2*residue U r M = 2*U.length*total U (fun i => reserve r (M i)) := by
  have a := congrArg (tariff r*·) (dispersion U (fun j => tagLine r (M j)))
  simp only [Stiltfinch.spread,residue,Stiltfinch.reserve,total_scale]
  grind

theorem mass_swap (L : List (Box d)) (v : Window d) (i j : Fin d) :
    Dunnock.mass L v i j=Dunnock.mass L v j i := by
  by_cases h : i=j
  · rw [h]
  simp only [Dunnock.mass,loadAt,lineSum,sum3,child,put_comm v i j _ _ h]
  omega

end Ternary.Alula
