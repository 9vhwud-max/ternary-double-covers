import Ternary.FlareBalance
/-! An exact limit of a relaxation with two observables. These are
actual individual windows, not the distribution of one cover. -/
namespace Ternary.FlareLimit
open DawnMix EmberPattern FlarePick Lower
set_option maxHeartbeats 5000000

def attainable (n s : Nat) := ∃ d, ∃ A M : List (Box (d+3)), ∃ x : Window d,
  Mixed A M ∧ Pairs A ∧
  data x A + left M first second third (tailVol x) = n ∧
  tax M first second third (tailVol x) = s

def pair (i : I) : Box 4 := (.omitOne 0,.omitOne 0,.omitOne 0,.omitOne i,())
def cold := [pair 0,pair 1,pair 2]
def bit (b : Bool) : Side := if b then .omitOne 0 else .one 0
def unitBox (i j k : Bool) (s : Side) : Box 4 := (bit i,bit j,bit k,s,())
def outside : List (Box 4) :=
  [unitBox false false false,unitBox false false true,unitBox false true false,
   unitBox false true true,unitBox true false false,unitBox true false true,
   unitBox true true false].flatMap fun f => [f (.one 0), f (.omitOne 0)]

theorem low : attainable 7 12 := by
  have h : ∀ i j k l : Fin 3, tally cold (i,j,k,l,()) +
      2*tally outside (i,j,k,l,()) = 2 := by decide +kernel
  refine ⟨1,cold,outside,(none,()),?_,?_,?_,?_⟩
  · intro t;obtain ⟨i,j,k,l,⟨⟩⟩ := t;exact h i j k l
  · unfold Pairs;decide +kernel
  · decide +kernel
  · decide +kernel

def code (i j k : I) : Box 3 := (.omitOne i,.omitOne j,.omitOne k,())
def hot := [code 1 1 2,code 1 2 0,code 0 0 2,code 0 2 1,code 2 1 1,code 2 0 0]
def vertex (i j k : I) : Box 3 := (.one i,.one j,.one k,())
def holes3 := [vertex 0 1 0,vertex 1 0 1,vertex 2 2 2]

theorem high : attainable 9 9 := by
  have h : ∀ i j k : Fin 3, tally hot (i,j,k,()) + 2*tally holes3 (i,j,k,()) = 2 := by
    decide +kernel
  refine ⟨0,hot,holes3,(),?_,?_,?_,?_⟩
  · intro t;obtain ⟨i,j,k,⟨⟩⟩ := t;exact h i j k
  · unfold Pairs;decide +kernel
  · decide +kernel
  · decide +kernel

theorem support (n s : Nat) (h : attainable n s) : 45 ≤ 3*n + 2*s := by
  obtain ⟨d,A,M,x,r,p,rfl,rfl⟩ := h
  exact combined (u:=first) (v:=second) (w:=third)
    (fun b m => (p b m).1) (fun b m => (p b m).2.1) (fun b m => (p b m).2.2) (rows r x)

/-- Scaling by integer frequencies allows any rational mixture. -/
def feasible (l n s : Nat) : Prop :=
  36*l+s ≤ 6*n ∧ ∀ a b c : Nat, (∀ i j, attainable i j → c ≤ a*i+b*j) → c*l ≤ a*n+b*s

theorem sharp : (∀ l n s, feasible l n s → 39*l ≤ 5*n) ∧ feasible 5 39 54 := by
  constructor
  · intro l n s h
    have := h.2 3 2 45 support
    have := h.1;omega
  refine ⟨by decide,fun a b c h => ?_⟩
  have := h 7 12 low
  have := h 9 9 high
  omega

end Ternary.FlareLimit
