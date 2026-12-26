import Ternary.ZosteropsBound

/-! Ternary sums and their permutations. -/
namespace Ternary.Auk
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
open Heron Pine


abbrev Ink := Fin 3
abbrev Map2 := Ink → Ink → Nat
abbrev Map3 := Ink → Ink → Ink → Nat

theorem ink3 (a : Ink) : a=0 ∨ a=1 ∨ a=2 := by revert a; decide

theorem other_two (x : Ink) : ∃ a b : Ink, a ≠ x ∧ b ≠ x ∧ a ≠ b := by
  rcases ink3 x with rfl|rfl|rfl
  · exact ⟨1,2,by decide⟩
  · exact ⟨0,2,by decide⟩
  · exact ⟨0,1,by decide⟩

theorem last_ink {a b : Ink} (_ne : a≠b) : ∃ c : Ink, c≠a ∧ c≠b := by
  obtain ⟨x,y,p,q,r⟩ := other_two a
  by_cases e : x=b
  · exact ⟨y,q,fun g => r (e.trans g.symm)⟩
  exact ⟨x,p,e⟩

theorem shuffled (f : Ink → Nat) {a b c : Ink} (p : b≠a) (q : c≠a) (r : b≠c) :
    sum3 f = f a + f b + f c := by
  unfold sum3
  rcases ink3 a with rfl|rfl|rfl <;>
    rcases ink3 b with rfl|rfl|rfl <;>
    rcases ink3 c with rfl|rfl|rfl <;>
      first | exact False.elim (p (by rfl)) | exact False.elim (q (by rfl)) |
        exact False.elim (r (by rfl)) | omega

theorem bounded3 (f : Ink → Nat) {n : Nat} (h : ∀ i, f i ≤ n) : sum3 f ≤ 3*n := by
  have a := h 0; have b := h 1; have c := h 2
  unfold sum3; omega

theorem upper3 (f : Ink → Nat) {n : Nat} (h : ∀ i, f i ≤ n) (x : Ink) :
    sum3 f ≤ f x + 2*n := by
  obtain ⟨a,b,p,q,r⟩ := other_two x
  have h1 := h a; have h2 := h b
  rw [shuffled f p q r]
  omega

theorem one3 (f : Ink → Nat) (x : Ink) : f x ≤ sum3 f :=
  Zosterops.one_slot f x

theorem switch3 (f : Map2) :
    sum3 (fun i => sum3 (f i)) = sum3 (fun j => sum3 (fun i => f i j)) := by
  simp only [sum3]; omega

theorem lower3 (f : Ink → Nat) {n : Nat} (h : ∀ i, n ≤ f i) : 3*n ≤ sum3 f := by
  have a := h 0; have b := h 1; have c := h 2
  unfold sum3; omega

theorem total3 {α : Type} (xs : List α) (f : Ink → α → Nat) :
    sum3 (fun i => total xs (f i)) = total xs (fun a => sum3 (fun i => f i a)) := by
  simp only [sum3,total_plus]

theorem sum3_eq {f g : Ink → Nat} (h : ∀ i, f i=g i) : sum3 f=sum3 g :=
  congrArg sum3 (funext h)

end Ternary.Auk
