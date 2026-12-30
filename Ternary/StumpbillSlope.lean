import Ternary.StumpbillStrict

/-! The second colour is determined bitwise along each reserve. -/
namespace Ternary.Stumpbill
open Cycle Lift
set_option maxHeartbeats 6410000
set_option maxRecDepth 6416

open Palehead Maskedowl Harlequin
variable {d t h : Nat}

theorem trail_bits {P : Pack d} {l r u v : P.Key} {i : Nat}
    (e : trail P l r u v) (s : slope P h) (w : i≤h)
    (a : Same i (P.fst l+P.fst r) (P.fst u+P.fst v)) :
    Same i (P.snd l+P.snd r) (P.snd u+P.snd v) ∧ Same i (P.fst r) (P.fst v) := by
  rcases e with ⟨b,rfl⟩|⟨rfl,b⟩
  · exact ⟨plus (s b i w (strip a (reflex _ _))) (reflex _ _),reflex _ _⟩
  · have k := strip_first a (reflex _ _)
    exact ⟨plus (reflex _ _) (s b i w k),k⟩

theorem slope_node {P : Pack d} (b : strict P h) (s : slope P h) (t : Nat) :
    slope (node h t P) (h+1) := by
  rintro ⟨z,l,r⟩ ⟨w,u,v⟩ e i f a
  by_cases lo : i≤h
  · have g : Same i (P.fst l + P.fst r) (P.fst u + P.fst v) :=
      strip_first a (narrow (blank h (z.2%2) (w.2%2)) lo)
    have ⟨c,d⟩ := trail_bits (route e).2 s lo g
    exact plus (narrow (paired c) (Nat.le_succ i)) (cut d lo)
  · have k : i=h+1 := by omega
    subst i
    have u := strict_node b t e a
    rw [u]
    exact reflex _ _

theorem start : strict seed 0 ∧ slope seed 0 := by
  constructor
  · rintro ⟨⟩ ⟨⟩ _ _
    rfl
  · intro _ _ _ i _ _
    exact reflex i 0

end Ternary.Stumpbill
