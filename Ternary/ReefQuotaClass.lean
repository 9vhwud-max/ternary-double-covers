import Ternary.ReefQuotaSafe

/-! Each color class realizes an actual mixed cover. -/
namespace Ternary.ReefQuota
open Cycle Lift
set_option maxHeartbeats 9880000
set_option maxRecDepth 9886

open BraidPly (Family)
open GroveBulk (Portal)
open BraidHold (tree)
open BraidKeys (Mean)
open ReefPair (Coloring)
open Maskedowl (Pack Valid)
open Wrenlet (Built)
open Rubythroat (part mass)
variable {k F A N h i j t d a b r M G : Nat} {X : Family}
open ReefLabels (plan)
theorem built (L : Coloring X M) (i : Nat) :
    Built X.board.d (mass (group L i) (Wrenlet.gain (plan L))) (group L i).length := by
  have n : (plan L).keys.Nodup := ForkBoard.distinct X.board
  have t : (group L i).Nodup := n.filter _
  exact Wrenlet.pack (ReefLabels.valid L) (safe L) t (mono L i)
    (fun _ j => (Rubythroat.part_mem j).1)

theorem choose (L : Coloring X M) (m : 0<M) (p q t : Nat)
    (e : q*(plan L).keys.length+M*t≤p*mass (plan L).keys (Wrenlet.gain (plan L))) :
    ∃ r b, Built X.board.d r b ∧ q*b+t≤p*r := by
  obtain ⟨i,_,h⟩ := Rubythroat.choose_class (plan L).keys (plan L).fst
    (Wrenlet.gain (plan L)) M p q t m (fun x _ => L.limit x) e
  exact ⟨_,_,built L i,h⟩

end Ternary.ReefQuota
