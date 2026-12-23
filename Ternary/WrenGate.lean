import Ternary.WrenTwelve

/-! Even requiring each of the nine lower-dimensional tables to come
from a real double cover does not enforce joint realizability. -/
namespace Ternary.Wren
open Lower Chart Joint
set_option maxHeartbeats 2600000

open Support (P2 P3 l300 l301 l310 l311 l320 l321 flags2 bound)

def ghost := shape 0 0 2 2 3 1 0 4

def plane (L : List (Box 2)) : P2 :=
  ((C L 0, Xi L 0), (Xi L 1, Xij L 0 1))

def marginal (a b : P2) : Prop :=
  ∃ X Y Z : List (Box 2), Double X ∧ Double Y ∧ Double Z ∧
    flags2 a b (plane X) (plane Y) (plane Z)

private def letter (n : Nat) : Side :=
  if h : n < 3 then .one ⟨n,h⟩ else .omitOne ⟨n%3,by omega⟩

private def decode (l : List Nat) : List (Box 2) :=
  l.map fun n => (letter (n/10),letter (n%10),())

private def t2004 := decode [0,0,34,35,43,53]
private def t2113 := decode [0,4,12,34,35,43,51]
private def t2203 := decode [0,0,30,30,33,43,53]
private def t0033 := decode [3,4,5,33,34,35]
private def t0303 := decode [30,33,40,43,50,53]
private def t0322 := decode [3,3,30,33,33,40,50]

private theorem check {L : List (Box 2)} (h : ∀ x y : Fin 3, tally L (x,y,()) = 2) :
    Double L := fun w => h w.1 w.2.1

theorem not_independent :
    marginal (l300 ghost) (l301 ghost) ∧
    marginal (l310 ghost) (l311 ghost) ∧
    marginal (l320 ghost) (l321 ghost) ∧
    ¬ ∃ L : List (Box 3), Double L ∧ view L = ghost := by
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨t0033,t0303,t0322,check ?_,check ?_,check ?_,?_⟩
    all_goals try unfold flags2 bound
    all_goals decide +kernel
  · refine ⟨t0033,t2203,t2203,check ?_,check ?_,check ?_,?_⟩
    all_goals try unfold flags2 bound
    all_goals decide +kernel
  · refine ⟨t2004,t2113,t2113,check ?_,check ?_,check ?_,?_⟩
    all_goals try unfold flags2 bound
    all_goals decide +kernel
  · rintro ⟨L,h,e⟩
    have forced := accepted_view h
    rw [e, show accepted ghost = false by decide +kernel] at forced
    contradiction

end Ternary.Wren
