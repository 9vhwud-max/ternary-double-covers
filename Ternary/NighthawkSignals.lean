import Ternary.NunbirdPrice

/-! Classify signals by the existence of a high representation. -/
namespace Ternary.Nighthawk
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow Nunbird
variable {α : Type} {S : List α} {f : α → Signal d}
  {g : α → Signal (d+1)} {V : List (List (Box d))}

def Strong (u : Signal d) :=
  ∃ C : List (Box d), Panel C ∧ Twice C ∧ u=bit C

def LegalBit (u : Signal d) :=
  Strong u ∨ ∃ C : List (Box d), Panel C ∧ u=firstBit C

/-- Count a low signal only when it has no high representation. -/
noncomputable def pressure (u : Signal d) : Signal d :=
  if Strong u then fun _ => 0 else u

def Good (S : List α) (f : α → Signal d) := ∀ a∈S, LegalBit (f a)
def Clean (S : List α) (f : α → Signal d) :=
  ∀ x : Point d, total S (fun a => pressure (f a) (Nene.here x))≤1

def Start (S : List α) (f : α → Signal d) :=
  (∀ a∈S, Strong (f a)) ∧ ∀ x : Point d, total S (fun a => f a (Nene.here x))≤1

def Covered (S : List α) (f : α → Signal d) (M : List (Box d)) :=
  ∀ w, 1≤total S (fun a => f a w)+total M (mark w)

theorem high_letter {u : Signal (d+1)} (h : Strong u) (a) :
    Strong (cut u (some a)) := by
  obtain ⟨C,p,q,rfl⟩ := h
  exact ⟨crop (some a) C,panel_sub p (crop_row _ _),project_twice q a,fixed _ high a⟩

theorem good_cut {u : Signal (d+1)} (h : LegalBit u) (x : Cut) :
    LegalBit (cut u x) := by
  rcases h with h|⟨C,p,rfl⟩
  · cases x with
    | some a => exact .inl (high_letter h a)
    | none =>
      obtain ⟨C,p,q,rfl⟩ := h
      rcases fork p with k|⟨a,k⟩
      · exact .inr ⟨Row C,panel_sub p (fun _ m => m),star_pair k⟩
      exact .inl ⟨_,panel_sub p (crop_row _ _),project_twice q a,star_single k⟩
  exact .inr ⟨_,panel_sub p (crop_row _ x),low_child C x⟩

theorem branch_good (h : Good S g) (x) : Good S (lower g x) :=
  fun a m => good_cut (h a m) x

theorem branch_cover (h : Covered S g L) (x) :
    Covered S (lower g x) (crop x L) := by
  intro w;rw [←mark_crop];exact h (x,w)

end Ternary.Nighthawk
