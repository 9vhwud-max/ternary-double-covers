import Ternary.LobeliaVarianceIntegral

/-! The centred identity for a parity-sensitive extension reading. -/
namespace Ternary.LobeliaRebate
open Cycle Lift
set_option maxHeartbeats 17100000
set_option maxRecDepth 17106

open Lower Chart Plover Heron Pine Auk Eider Dotterel Flamingo Gallinule
open Blackcap Cassowary Dunnock Hoatzin
open Skua hiding fund
open Stiltfinch (sqGap sqGap_expand)
open LobeliaProfile LobeliaRates LobeliaBid LobeliaPaired LobeliaCost LobeliaAccept
open Bobwhite (blanks)
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
  {i j k : Fin d} {x y z : Ink}
open LobeliaBoundaries
open LobeliaPosition
open LobeliaVariance
open Alula (mass_swap)
/-- Centring at fifty-six lets the identity run over natural numbers. -/
theorem dispersion {α : Type} (U : List α) (x : α → Nat) :
    total U (fun i => total U (fun j => sqGap (x i) (x j)))+
      2*sqGap (total U x) (56*U.length) =
    2*U.length*total U (fun i => sqGap (x i) 56) := by
  have a := equal_on U fun i _ => equal_on U fun j _ => sqGap_expand (x i) (x j)
  have b := equal_on U fun i _ => sqGap_expand (x i) 56
  have c := sqGap_expand (total U x) (56*U.length)
  simp only [total_plus,total_const,total_scale,scale_back] at a b
  have t := congrArg (fun z => 2*U.length*z) b
  grind

def residue {α : Type} (U : List α) (r : Nat) (M R : α → Nat) :=
  tariff r*sqGap (total U (fun j => tagLine r (M j) (R j))) (56*U.length)

theorem balance_line {α : Type} (U : List α) (r : Nat) (M R : α → Nat) :
    total U (fun i => total U (fun j => LobeliaProfile.spread r (M i) (R i) (M j) (R j)))+
      2*residue U r M R = 2*U.length*total U (fun i => reserve r (M i) (R i)) := by
  have a := congrArg (tariff r*·) (dispersion U (fun j => tagLine r (M j) (R j)))
  simp only [LobeliaProfile.spread,residue,LobeliaProfile.reserve,total_scale]
  grind

end Ternary.LobeliaRebate
