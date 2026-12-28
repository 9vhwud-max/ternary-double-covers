import Ternary.BabblerStar

/-! A special row has a full trigger and a fixed tag. -/
namespace Ternary.Babbler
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
open Nighthawk Fruitcrow
variable {u : α → Signal 3} {B : List (Box 3)} {r : Pattern 3}

def Tagged (f : Signal 5) :=
  Strong (cut f none) ∧ ∃ v : Fin 3, ∀ (a : Fin 3) (x : Point 3),
    twin f (Nene.here x)≤f (some v,some a,Nene.here x)

theorem tagged {C : List (Box 5)} {v} (p : Panel C) (t : Twice C)
    (k : Single C v) (s : Special (twin (bit C))) : Tagged (bit C) := by
  have h : Strong (cut (bit C) none) :=
    ⟨_,panel_sub p (crop_row _ _),project_twice t v,star_single k⟩
  refine ⟨h,v,fun a x => ?_⟩
  have q := unspent_high h x a
  have i : ¬Strong (cut (cut (bit C) none) none) := s.1
  rw [pressure,ite_eq_right i] at q
  have l : cut (bit C) none=cut (bit C) (some v) :=
    (star_single k).trans (fixed _ high v).symm
  exact Nat.le_trans q (Nat.le_of_eq (congrFun l (some a,Nene.here x)))

theorem direction {f : Signal 5} (h : Strong f) (s : Special (twin f)) :
    Tagged f ∨ Tagged (mirror f) := by
  obtain ⟨C,p,t,rfl⟩ := h
  rcases fork p with q|⟨v,k⟩
  · have g : Panel (Row C) := panel_sub p (fun _ m => m)
    rcases fork g with r|⟨v,k⟩
    · obtain ⟨z,_,m⟩ := s.2
      have y : twin (bit C)=(fun _ => 0) := by
        rw [twin,star_pair q,low_child,pair_nil r]
        funext w;simp [firstBit,sheet,low]
      rw [y,sum_unit,Nat.mul_zero] at m
      contradiction
    have a : (turn (α:=Side))=reorder (firstTwo 1 0).read := rfl
    have m : Panel (C.map turn) := by
      rw [a];exact ordered_panels (firstTwo 1 0) (V:=[C]) (by simpa using p) _ List.mem_cons_self
    have u : Twice (C.map turn) := by
      intro x;rw [a,same_tally];exact t _
    have y : Single (C.map turn) v := by
      intro b n;obtain ⟨c,l,rfl⟩ := List.mem_map.mp n
      exact k _ (List.mem_map_of_mem (f:=fun w : Box 5 => w.2) l)
    right
    have w : Special (twin (mirror (bit C))) := s
    rw [turn_bit] at w ⊢
    exact tagged m u y w
  exact .inl (tagged p t k s)

end Ternary.Babbler
