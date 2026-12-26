import Ternary.GreylagInduction

/-! A chain of pair supports meets the recursive hypothesis. -/
namespace Ternary.Greylag
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar
variable {j d : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}

/-- Once a pair appears, all subsequent sides of that occurrence
are pairs. Singleton colours and the change point may vary. -/
def Stair : {j : Nat} → Box j → Prop
  | 0, _ => True
  | _+1, b => Stair b.2 ∧ (isPair b.1=1 → AllPair b.2)

theorem pure_stair {b : Box j} (p : AllPair b) : Stair b := by
  induction j with
  | zero => trivial
  | succ j ih =>
    obtain ⟨s,b⟩ := b
    cases s with
    | one _ => contradiction
    | omitOne _ => exact ⟨ih p,fun _ => p⟩

theorem stair_crop {B : List (Box (j+1))} (h : ∀ b∈B, Stair b) (u : Cut) :
    ∀ a∈crop u B, Stair a := by
  induction B with
  | nil => simp [crop]
  | cons b B ih =>
    have ht := ih (fun a ha => h a (by simp [ha]))
    have hb : Stair b.2 := (h b List.mem_cons_self).1
    rw [crop]
    split
    · intro a ha
      rcases List.mem_cons.mp ha with e|e
      · subst a; exact hb
      exact ht a e
    · exact ht

theorem stair_even {B : List (Box (j+1))} (h : ∀ b∈B, Stair b)
    (w : Window j) (hw : 0<Fulmar.stars w) : carry B w%2=0 := by
  induction B with
  | nil => rfl
  | cons b B ih =>
    have ht := ih (fun a ha => h a (by simp [ha]))
    have hb : (isPair b.1*vol w b.2)%2=0 := by
      by_cases e : isPair b.1=1
      · obtain ⟨n,he⟩ := Nat.exists_eq_add_of_le (show 1≤Fulmar.stars w from hw)
        have hvol := volume_pair ((h b List.mem_cons_self).2 e) w
        rw [he,Nat.pow_add,Nat.pow_one] at hvol
        rw [e,Nat.one_mul]; omega
      have z : isPair b.1=0 := by cases hh : b.1 <;> simp [hh,isPair] at e ⊢
      simp [z]
    unfold carry at ht ⊢
    rw [total_cons]; omega

theorem stair_ready (h : ∀ b∈L, Stair b) : Ready L := by
  induction j with
  | zero => trivial
  | succ j ih => exact ⟨stair_even h,fun u => ih (stair_crop h u)⟩

theorem pure_sound (h : Pure L) (e : Twice L) : Sound L :=
  ⟨even e,stair_ready (fun b hb => pure_stair (h b hb))⟩

end Ternary.Greylag
