import Ternary.AsphodelCellsLand

/-! A third mark forced by two parallel panels. -/
namespace Ternary.AsphodelClashPair
open Cycle Lift
set_option maxHeartbeats 16740000
set_option maxRecDepth 16746

open Lower Chart
variable {d : Nat} {L : List (Box d)} {b e f : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v w z : Window d}
open Whiteneck Violetcap Specklewing
variable {x y a t u r s : Ink}
open Moorhen Olivewing Bluehood Redcrest Ridgetop

open AsphodelWitness AsphodelFuse
open AsphodelLoom
open AsphodelWeft
open AsphodelPulse
open AsphodelEvenness
open AsphodelTrit
open AsphodelBoard AsphodelBoth
open AsphodelLetter
open AsphodelDirection
open AsphodelPosition
open AsphodelPlaces
open AsphodelRemainderPair
open AsphodelThread AsphodelChoice
variable {B C D E F : Box d}
open AsphodelWarp
open AsphodelTrap
open AsphodelLedge AsphodelSquare AsphodelSplit
open AsphodelKey
open AsphodelMate
open AsphodelLink
open AsphodelCrossing
open AsphodelSlant
open AsphodelArch
open AsphodelCells
variable {m : Fin d}
theorem no_parallel (g : Upright L) (p : Panel L z i j k a)
    (q : Panel L z i j l a) (pk : On L z k) (pl : On L z l)
    (kl : k≠l) (ik : i≠k) (jk : j≠k) (il : i≠l) (jl : j≠l) : False := by
  obtain ⟨D,E,d0,e0,de,eq⟩ := double_strip p pl kl
  obtain ⟨y,dy,ey⟩ := two_free (omission (axis D j)) (omission (axis E j))
  obtain ⟨C,c0,cy⟩ := choose_strip q y
  obtain ⟨x,hx⟩ := pk.ink
  obtain ⟨r,hr⟩ := pl.ink
  obtain ⟨t,xt,ct⟩ := two_free x (omission (axis C k))
  obtain ⟨u,ru,du⟩ := two_free r (omission (axis D l))
  have nt : axis z k≠some t := by rw [hx];exact fun h => xt (Option.some.inj h)
  have nu : axis z l≠some u := by rw [hr];exact fun h => ru (Option.some.inj h)
  have dm := land d0 pl kl ik jk nt dy du
  have em := land e0 pl kl ik jk nt ey (by rw [←eq];exact du)
  have cm := land c0 pk kl.symm il jl nu cy ct
  rw [site_rev kl.symm] at cm
  exact three (g.ceiling _) dm em cm de (AsphodelCells.separate d0 c0 pl kl)
    (AsphodelCells.separate e0 c0 pl kl)

end Ternary.AsphodelClashPair
