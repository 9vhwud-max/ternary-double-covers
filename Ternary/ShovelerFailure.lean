import Ternary.ShovelerMain

/-! The exact obstruction stated as a triple of actual occurrences. -/
namespace Ternary.Shoveler
open Lower Chart
set_option maxHeartbeats 2630000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Bulbul DawnMix
open scoped Classical
variable {d : Nat} {A M : List (Box (d+1))} {B P : List (Box (d+2))}
variable {T : Cut → Prop} {y : Cut} {w : Window d}
open Dovekie
/-- A simultaneous triple for which at most one colour has a pure tail. -/
def Obstruction (B : List (Box (d+2))) : Prop :=
  ∃ (y : Cut) (w : Window d) (c : Fin 3 → Box (d+2)) (v : Fin 3),
    (∀ i, c i∈B ∧ See (c i) y w i) ∧
    (∀ i, v≠i → ¬ AllPair (c i).2.2)

theorem exact_test : Joint B ↔ ¬Obstruction B := by
  constructor
  · rintro p ⟨y,w,c,v,f,k⟩
    obtain ⟨i,n,r⟩ := p y w (fun i => ⟨c i,f i⟩) v
    exact k i n (r (c i) (f i).1 (f i).2)
  intro g y w h v
  apply Classical.byContradiction
  intro a
  have t (i) : ∃ b∈B, See b y w i ∧ (v≠i → ¬ AllPair b.2.2) := by
    by_cases l : v=i
    · obtain ⟨b,bh,m⟩ := h i
      exact ⟨b,bh,m,fun z => (z l).elim⟩
    have f : ¬ ∀ b∈B, See b y w i → AllPair b.2.2 := fun r => a ⟨i,l,r⟩
    obtain ⟨b,x⟩ := Classical.not_forall.mp f
    obtain ⟨bh,r⟩ := Classical.not_forall.mp x
    obtain ⟨m,k⟩ := Classical.not_forall.mp r
    exact ⟨b,bh,m,fun _ => k⟩
  have q := Classical.axiomOfChoice t
  obtain ⟨c,hc⟩ := q
  exact g ⟨y,w,c,v,fun i => ⟨(hc i).1,(hc i).2.1⟩,fun i => (hc i).2.2⟩

def Fails : {d : Nat} → List (Box (d+1)) → Prop
  | 0, _ => False
  | _+1, B => Obstruction B ∨ Fails (skip B)

theorem no_failure (h : ¬Fails A) : Fits d A := by
  induction d with
  | zero => exact fun _ _ => trivial
  | succ d ih =>
    exact ⟨exact_test.mpr (fun r => h (.inl r)),ih (fun r => h (.inr r))⟩

theorem necessary (h : Mixed A M) (c : A.length+M.length < 2^(d+1)+live A) :
    Fails A := by
  apply Classical.byContradiction
  intro p
  exact (Nat.not_le_of_gt c) (trios h (no_failure p))

end Ternary.Shoveler
