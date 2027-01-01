import Ternary.LobeliaAcceptAll

/-! The two prices sharing a line use the correct transverse axis. -/
namespace Ternary.LobeliaBoundaries
open Cycle Lift
set_option maxHeartbeats 17070000
set_option maxRecDepth 17076

open Lower Chart Plover Heron Pine Auk Eider Dotterel Flamingo Gallinule
open Blackcap Cassowary Dunnock Hoatzin
open Skua hiding fund
open Stiltfinch (sqGap sqGap_expand)
open LobeliaProfile LobeliaRates LobeliaBid LobeliaPaired LobeliaCost LobeliaAccept
open Bobwhite (blanks)
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
  {i j k : Fin d} {x y z : Ink}
def payAt (L : List (Box d)) (v : Window d) (i j k : Fin d) :=
  entry (halfAt L v) (mass L v i j) (loadAt L v j) (loadAt L v i)
    (blanks L v i j) (loadAt L v k%2) (Xantus.balanced L v k) +
    LobeliaProfile.spread (loadAt L v k) (mass L v k i) (loadAt L v i)
      (mass L v k j) (loadAt L v j)

variable {V : Chart3 d}

theorem mapped (h : Marking V i j k) (L : List (Box d)) (a b c : Ink) :
    payAt L (V a b c) i j k=offer (marks L V) a b c := by
  rw [payAt,balance_marking h]
  simp only [blanks,Dunnock.mass,loadAt,lineSum,h.first,h.second,h.third]
  rfl

theorem mapped_side (h : Marking V i j k) (L : List (Box d)) :
    volume3 (fun a b c => payAt L (V a b c) i j k)=sideSum (marks L V) := by
  simp only [mapped h]
  rfl

end Ternary.LobeliaBoundaries
