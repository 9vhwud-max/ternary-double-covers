import Ternary.FlycatcherBudget

/-! A newly lost word needs simultaneous witnesses of three colours. -/
namespace Ternary.Flycatcher
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

/-- All three omission classes have a tail mark at the same word. -/
def Triple (B : List (Box (j+1))) (w : Window j) :=
  ∀ a, ∃ b∈B, b.1=Side.omitOne a ∧ mark w b.2=1

theorem vanish {w : Window j} (h : total L (mark w)=0) :
    ∀ b∈L, vol w b % 2=0 := by
  induction L with
  | nil => simp
  | cons b L ih =>
    rw [total_cons,mark] at h
    intro a ha
    rcases List.mem_cons.mp ha with e|e
    · subst a;omega
    exact ih (by omega) a e

theorem leading_parity {w : Window j} {a}
    (h : ∀ b∈B, b.1=Side.omitOne a → vol w b.2%2=0)
    (p : ∀ b∈B, shows none b.1=1 → vol w b.2%2=0) :
    carry B w % 2 = total B (vol (d:=j+1) (some a,w)) % 2 := by
  induction B with
  | nil => rfl
  | cons b B ih =>
    have hi := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
      (fun c hc => p c (List.mem_cons_of_mem _ hc))
    have hb : isPair b.1*vol w b.2%2 = overlap (some a) b.1*vol w b.2%2 := by
      have hx : ∀ (s : Side) (z : Fin 3), shows none s=1 ∨ s=Side.omitOne z ∨
          isPair s=overlap (some z) s := by
        intro s; cases s <;> rename_i t <;> revert t <;> decide
      rcases hx b.1 a with g|g|g
      · have := p b List.mem_cons_self g
        rw [Nat.mul_mod,Nat.mul_mod (overlap (some a) b.1),this]
        simp
      · have := h b List.mem_cons_self g
        rw [Nat.mul_mod,Nat.mul_mod (overlap (some a) b.1),this]
        simp
      rw [g]
    unfold carry at hi ⊢
    rw [total_cons,total_cons]
    change (_+_)%2 = (overlap (some a) b.1*vol w b.2+_)%2
    rw [Nat.add_mod,hb,hi,←Nat.add_mod]

theorem all_colours {w : Window j} (he : Even B)
    (hc : carry B w % 2 ≠ 0) (hp : ¬Active (crop none B) w) :
    Triple B w := by
  intro a
  apply Classical.byContradiction
  intro hn
  have h (b) (hb : b∈B) (eq : b.1=Side.omitOne a) : vol w b.2%2=0 := by
    have ht : vol w b.2%2≠1 := fun e => hn ⟨b,hb,eq,e⟩
    omega
  have hz : total (crop none B) (mark w)=0 := by
    apply Classical.byContradiction
    exact fun ht => hp (.inr ht)
  exact hc ((leading_parity h (fun b hb hs => vanish hz b.2 (crop_mem hb _ hs))).trans (he _))

end Ternary.Flycatcher
