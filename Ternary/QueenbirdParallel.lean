import Ternary.StumpbillSlope

/-! Recovering an origin when one child is fixed. -/
namespace Ternary.Queenbird
open Cycle Lift
set_option maxHeartbeats 6420000
set_option maxRecDepth 6426

open Maskedowl Harlequin Stumpbill
variable {d t h : Nat}

def safe (P : Pack d) (h : Nat) : Prop :=
  ∀ {x y z : P.Key}, reaches P x z → reaches P y z →
    Same h (P.fst x) (P.fst y) → Same (h-1) (P.snd x) (P.snd y) → x=y

theorem by_side {P : Pack d} {l r u v a b : P.Key}
    (safeP : safe P h) (w : reaches P l a) (x : reaches P u a)
    (y : reaches P r b) (z : reaches P v b)
    (C : Same h (P.fst l) (P.fst u) ∧ Same (h-1) (P.snd l) (P.snd u) ∧
         Same h (P.fst r) (P.fst v) ∧ Same (h-1) (P.snd r) (P.snd v)) :
    l=u ∧ r=v :=
  ⟨safeP w x C.1 C.2.1, safeP y z C.2.2.1 C.2.2.2⟩

theorem parallel_cases {P : Pack d} {l r u v a b : P.Key}
    (safeP : safe P h) (e : trail P l r a b) (f : trail P u v a b)
    (p : Same h (P.fst l + P.fst r) (P.fst u + P.fst v))
    (q : Same h (2*(P.snd l+P.snd r)+P.fst r%2^h)
                    (2*(P.snd u+P.snd v)+P.fst v%2^h))
    (k : l=u ∨ r=v) : l=u ∧ r=v := by
  have both {x y : P.Key} (g : trail P x y a b) : reaches P x a ∧ reaches P y b := by
    rcases g with ⟨c,rfl⟩|⟨rfl,c⟩
    · exact ⟨c,stand _ _⟩
    · exact ⟨stand _ _,c⟩
  apply by_side safeP (both e).1 (both f).1 (both e).2 (both f).2
  apply same_side p q
  rcases k with k|k
  · rw [k]; exact Or.inl ⟨rfl,rfl⟩
  · rw [k]; exact Or.inr ⟨rfl,rfl⟩

end Ternary.Queenbird
