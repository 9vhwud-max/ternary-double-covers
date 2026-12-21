import Ternary.FoldBitsPair

namespace Ternary.Span.Words
open Chart Lower

abbrev Pattern := Fin 5 → Fin 3
def z (a b c d e : Fin 3) (i : Fin 5) :=
  match i with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e

def seeds := [z 1 1 1 1 1, z 2 2 2 2 2, z 0 2 2 1 1, z 1 0 2 2 1, z 1 1 0 2 2, z 2 1 1 0 2, z 2 2 1 1 0]
def d0 := [z 0 0 2 1 1, z 0 0 2 2 1, z 0 1 0 1 1, z 0 1 0 2 2, z 2 0 1 1 0, z 2 0 2 2 0]
def d1 := [z 0 1 1 0 2, z 0 2 0 1 1, z 0 2 0 2 2, z 0 2 1 0 2, z 1 0 1 1 0, z 1 0 2 2 0]
def d2 := [z 0 1 1 1 1, z 0 1 1 2 2, z 0 1 2 2 0, z 0 2 2 0 1, z 2 0 1 1 0, z 2 0 2 2 0]
def d3 := [z 0 1 0 2 2, z 0 1 1 1 1, z 0 1 2 2 1, z 0 2 2 0 1, z 2 0 1 1 0, z 2 0 2 2 0]
def d4 := [z 0 1 1 1 1, z 0 1 1 2 2, z 0 2 2 1 1, z 0 2 2 2 2, z 1 0 2 2 0, z 2 0 1 1 0]

def bit (b : Bool) : Fin 3 := if b then 2 else 1
def occupied (t : Pattern) (a b c d e : Bool) :=
  match1 (t 0) (bit a) * match1 (t 1) (bit b) * match1 (t 2) (bit c) *
    match1 (t 3) (bit d) * match1 (t 4) (bit e)
def Light (D : List Pattern) := ∀ a b c d e,
  let n := total (seeds ++ D) (fun t => occupied t a b c d e)
  n=0 ∨ n=2

def Test (D : List Pattern) := ∀ r (i j k : Bool),
    total D (hit id r (bit i) (bit j) (bit k)) % 2 = 1

theorem sound {D} (t : Test D) : Odd D id := by
  rintro r i j k (rfl|rfl) (rfl|rfl) (rfl|rfl)
  · exact t r false false false
  · exact t r false false true
  · exact t r false true false
  · exact t r false true true
  · exact t r true false false
  · exact t r true false true
  · exact t r true true false
  exact t r true true true

def Demo (D : List Pattern) (a b c : Nat) :=
  D.length = 6 ∧ Odd D id ∧ Light D ∧ cnt D id 4 = a ∧ cnt D id 6 = b ∧ cnt D id 8 = c

theorem demo0 : Demo d0 2 0 4 := by
  refine ⟨rfl,sound ?_,?_,?_,?_,?_⟩
  · unfold Test;decide +kernel
  · unfold Light;decide +kernel
  all_goals decide +kernel

theorem demo1 : Demo d1 0 0 6 := by
  refine ⟨rfl,sound ?_,?_,?_,?_,?_⟩
  · unfold Test;decide +kernel
  · unfold Light;decide +kernel
  all_goals decide +kernel

theorem demo2 : Demo d2 1 2 3 := by
  refine ⟨rfl,sound ?_,?_,?_,?_,?_⟩
  · unfold Test;decide +kernel
  · unfold Light;decide +kernel
  all_goals decide +kernel

theorem demo3 : Demo d3 0 2 4 := by
  refine ⟨rfl,sound ?_,?_,?_,?_,?_⟩
  · unfold Test;decide +kernel
  · unfold Light;decide +kernel
  all_goals decide +kernel

theorem demo4 : Demo d4 0 4 2 := by
  refine ⟨rfl,sound ?_,?_,?_,?_,?_⟩
  · unfold Test;decide +kernel
  · unfold Light;decide +kernel
  all_goals decide +kernel

end Ternary.Span.Words
