import Ternary.PratincoleReserve

/-! An exact splitting lemma for any two integer budgets. -/
namespace Ternary.Pratincole
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}


def assign (a b c d : Nat) : Cut → Nat
  | some 0 => a
  | some 1 => b
  | some 2 => c
  | none => d

theorem portion (f : Cut → Nat) {m n : Nat} (h : Greylag.four f≤m+n) :
    ∃ g : Cut → Nat, Greylag.four g≤m ∧ Greylag.four (fun u => f u-g u)≤n := by
  let a := min (f (some 0)) m
  let b := min (f (some 1)) (m-a)
  let c := min (f (some 2)) (m-a-b)
  let d := min (f none) (m-a-b-c)
  refine ⟨assign a b c d,?_⟩
  change a+b+c+d≤m ∧
    f (some 0)-a+(f (some 1)-b)+(f (some 2)-c)+(f none-d)≤n
  unfold Greylag.four at h
  unfold d c b a
  omega

theorem split_price {Z : Region j} {m n : Nat} (h : bill Z ≤ m+n) :
    ∃ Y X : Region j, bill Y ≤ m ∧ bill X ≤ n ∧ ∀ w, Z w → Y w ∨ X w := by
  induction j generalizing m n with
  | zero =>
    by_cases hm : bill Z ≤ m
    · exact ⟨Z,fun _ => False,hm,by rw [no_charge]; omega,fun _ h => .inl h⟩
    have hz : bill Z≤1 := by rw [bill];split <;> decide
    exact ⟨fun _ => False,Z,by rw [no_charge];omega,by omega,fun _ h => .inr h⟩
  | succ j ih =>
    let C (u : Cut) : Region j := fun w => Z (u,w)
    let f (u : Cut) := bill (C u)
    have ht : Greylag.four f≤2*m+2*n := by
      apply Nat.le_trans (up Z);omega
    obtain ⟨g,hg,hf⟩ := portion f ht
    have hh (u) : ∃ p : Region j × Region j,
        bill p.1≤g u ∧ bill p.2≤f u-g u ∧ ∀ w, C u w → p.1 w ∨ p.2 w := by
      have he : bill (C u)≤g u+(f u-g u) := by unfold f;omega
      obtain ⟨Y,X,hY,hX,hc⟩ := ih he
      exact ⟨(Y,X),hY,hX,hc⟩
    let p u := Classical.choose (hh u)
    have hp (u) : bill (p u).1≤g u ∧ bill (p u).2≤f u-g u ∧
        ∀ w, C u w → (p u).1 w ∨ (p u).2 w := Classical.choose_spec (hh u)
    refine ⟨fun w => (p w.1).1 w.2, fun w => (p w.1).2 w.2, ?_, ?_, ?_⟩
    · exact down (Nat.le_trans (four_mono (fun u => (hp u).1)) hg)
    · exact down (Nat.le_trans (four_mono (fun u => (hp u).2.1)) hf)
    exact fun w => (hp w.1).2.2 w.2

end Ternary.Pratincole
