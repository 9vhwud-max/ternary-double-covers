import Ternary.DawnFindSmall

namespace Ternary.DawnFind
open Lower CometCore Chart
set_option maxHeartbeats 4000000

def focus (p : Fin 3 × Option (Fin 3)) (s : Side) :=
  decide ((s.hit p.1 + (p.2.map s.hit).getD 0) % 2 = 1)

def tests : List (Fin 3 × Option (Fin 3)) :=
  [(0,none),(1,none),(2,none),(0,some 1),(1,some 2),(2,some 0)]

def useful : List Side → Bool
  | [_] => true
  | [a,b] => decide (∃ i, a.hit i = b.hit i)
  | [a,b,c] => decide (a = b ∨ b = c ∨ a = c)
  | _ => false

def symbol (i : Fin 6) : Side :=
  match i with
  | 0 => .one 0
  | 1 => .one 1
  | 2 => .one 2
  | 3 => .omitOne 0
  | 4 => .omitOne 1
  | 5 => .omitOne 2

def pass (a b c d e : Side) :=
  decide (a = b ∧ b = c ∧ c = d ∧ d = e) ||
    tests.any (fun p => useful ([a,b,c,d,e].filter (focus p)))

private theorem checked : ∀ a b c d e, pass (symbol a) (symbol b) (symbol c)
    (symbol d) (symbol e) = true := by decide +kernel

theorem axisTable (a b c d e : Side) : pass a b c d e = true := by
  have cap (s : Side) : ∃ i, s = symbol i := by
    cases s with
    | one i | omitOne i => revert i; decide
  obtain ⟨a,rfl⟩ := cap a; obtain ⟨b,rfl⟩ := cap b; obtain ⟨c,rfl⟩ := cap c
  obtain ⟨d,rfl⟩ := cap d; obtain ⟨e,rfl⟩ := cap e
  exact checked a b c d e

end Ternary.DawnFind
