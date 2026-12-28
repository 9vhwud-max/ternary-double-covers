import Ternary.CurassowLocate

/-! Pairwise separated possible depths rule out pooling. -/
namespace Ternary.Curassow
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird

variable {α : Type}

def apartInTime (f : α → Signal d) (a b : α) :=
  ∀ t, fires (f a) t → fires (f b) t → False

theorem not_two (S : List α) (f : α → Signal (d+1)) (e : S.Pairwise (apartInTime f)) :
    hits S f≤1 := by
  unfold hits
  induction S with
  | nil => exact Nat.zero_le _
  | cons a S ih =>
    obtain ⟨q,h⟩ := List.pairwise_cons.mp e
    rw [total_cons]
    have u := ih h
    by_cases r : pulse (f a)=1
    · have x : total S (fun b => pulse (f b))≤total S (fun _ => 0) := by
        apply total_le;intro b m
        have k : pulse (f b)≠1 := fun y => q b m 0 (by rw [fires];exact r)
          (by rw [fires];exact y)
        unfold pulse at k ⊢;omega
      rw [total_const,Nat.zero_mul] at x
      omega
    have v : pulse (f a)≤1 := by unfold pulse;omega
    omega

theorem isolated_time (S : List α) (f : α → Signal d) (e : S.Pairwise (apartInTime f)) :
    isolated S f := by
  induction d with
  | zero => trivial
  | succ d ih =>
    rw [isolated]
    refine ⟨not_two _ _ e,fun u => ih _ (e.imp ?_)⟩
    intro a b h t x y
    exact h (t+1) (by rw [fires];exact ⟨u,x⟩) (by rw [fires];exact ⟨u,y⟩)

end Ternary.Curassow
