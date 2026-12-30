import Ternary.QueenbirdParallel

/-! A common cell and an equal pair of colours fix the entire starting key. -/
namespace Ternary.Queenbird
open Cycle Lift
set_option maxHeartbeats 6420000
set_option maxRecDepth 6426

open Maskedowl Harlequin Stumpbill
variable {d t h : Nat}

theorem crossed {P : Pack d} {l r u v : P.Key}
    (b : strict P h) (s : slope P h)
    (e : reaches P l u ∨ reaches P u l) (f : reaches P r v ∨ reaches P v r)
    (p : Same h (P.fst l + P.fst r) (P.fst u + P.fst v))
    (q : Same h (2*(P.snd l+P.snd r)+P.fst r%2^h)
                    (2*(P.snd u+P.snd v)+P.fst v%2^h)) :
    l=u ∧ r=v := by
  have both {x y : P.Key} (a : reaches P x y ∨ reaches P y x) :
      ∀ i, i≤h → Same i (P.fst x) (P.fst y) → Same i (P.snd x) (P.snd y) := by
    intro i k j
    rcases a with a|a
    · exact s a i k j
    · exact swap (s a i k (swap j))
  have unique {x y : P.Key} (a : reaches P x y ∨ reaches P y x)
      (u : Same h (P.fst x) (P.fst y)) : x=y := by
    rcases a with a|a
    · exact b a u
    · exact (b a (swap u)).symm
  have ⟨m,n⟩ := cross_bits p q (both e) (both f)
  exact ⟨unique e m,unique f n⟩

theorem two_trails {P : Pack d} {l r u v a b : P.Key}
    (d0 : strict P h) (s : slope P h) (k : safe P h)
    (e : trail P l r a b) (f : trail P u v a b)
    (p : Same h (P.fst l + P.fst r) (P.fst u + P.fst v))
    (q : Same h (2*(P.snd l+P.snd r)+P.fst r%2^h)
                    (2*(P.snd u+P.snd v)+P.fst v%2^h)) :
    l=u ∧ r=v := by
  by_cases c : l=u ∨ r=v
  · exact parallel_cases k e f p q c
  apply crossed d0 s _ _ p q <;> unfold trail at e f <;> grind

theorem safe_node {P : Pack d} (b : strict P h) (s : slope P h) (k : safe P h)
    (t : Nat) : safe (node h t P) (h+1) := by
  rintro ⟨z,l,r⟩ ⟨w,u,v⟩ ⟨y,i,j⟩ e f p q
  obtain ⟨m,a⟩ := route e
  obtain ⟨n,c⟩ := route f
  obtain ⟨rfl,rfl⟩ := two_trails b s k a c (below p) q
  have d := root_unique m n (root_bit p)
  rw [d]

theorem safe_seed : safe seed 0 := by
  rintro ⟨⟩ ⟨⟩ _ _ _ _ _
  rfl

end Ternary.Queenbird
