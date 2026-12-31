import Ternary.AmberjayPrices

/-! A matrix isolating the selected pair forces a vacancy on the selected row. -/
namespace Ternary.Amberjay
open Cycle Lift
set_option maxHeartbeats 7190000
set_option maxRecDepth 7196

open Rustywing (Hue)
open Amberwing (tag)
open Dawnfinch (sign dot total)
open Waterjay (coord)
open Marshjay Larkjay
variable {d k : Nat}
open Greenjay
open Inkbird (Square Margins)

def mark (a b u v : Hue) : Int := if u=a ∧ v=b then 1 else 0

def Tests (L : List (Box d)) (e : Colors d) (i j : Fin d) (Q : Square) :=
  Margins Q ∧ ∀ b∈L, Q (tag (coord b i)) (tag (coord b j))=
    mark (e i) (e j) (tag (coord b i)) (tag (coord b j))

def Isolated (L : List (Box d)) (e : Colors d) :=
  ∀ i j, i≠j → ∃ Q, Tests L e i j Q

theorem vacancy {L : List (Box d)} {e : Colors d} (h : Isolated L e)
    {i j : Fin d} (n : i≠j) :
    ∃ g, ∀ b∈L, tag (coord b i)=e i → tag (coord b j)≠g := by
  obtain ⟨Q,m,t⟩ := h i j n
  apply Classical.byContradiction
  intro r
  have p (a : Hue) : Q (e i) a=if a=e j then 1 else 0 := by
    apply Classical.byContradiction
    intro v
    apply r
    refine ⟨a,?_⟩
    intro b k u w
    have f := t b k
    rw [u,w] at f
    exact v (by simpa [mark] using f)
  have s := m.1 (e i)
  have z (a : Hue) :
      (if (0:Hue)=a then 1 else 0)+(if (1:Hue)=a then 1 else 0)+
        (if (2:Hue)=a then 1 else 0)=(1:Int) := by revert a; decide
  rw [total,p,p,p,z] at s
  contradiction

theorem gaps {L : List (Box d)} {e : Colors d} (h : Isolated L e) (i : Fin d) :
    ∃ g : Colors d, ∀ l, l≠i → ∀ b∈L, tag (coord b i)=e i → tag (coord b l)≠g l := by
  have p (l : Fin d) : ∃ g, l≠i → ∀ b∈L, tag (coord b i)=e i → tag (coord b l)≠g := by
    by_cases n : l=i
    · exact ⟨0,fun r => (r n).elim⟩
    obtain ⟨a,v⟩ := vacancy h (Ne.symm n)
    exact ⟨a,fun _ => v⟩
  exact ⟨fun l => Classical.choose (p l),fun l => Classical.choose_spec (p l)⟩

end Ternary.Amberjay
