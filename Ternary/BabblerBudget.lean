import Ternary.BabblerTwelve

/-! The letter siblings pay at least forty-eight. -/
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

variable {v : α → Signal 5} {P : List (Box 5)}

theorem mask_two (P : List (Box 5)) :
    (crop none (crop none P)).length≤(crop none P).length ∧
    (crop none (crop none P)).length≤(crop none (P.map turn)).length := by
  induction P with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons b P ih =>
    have l : ((turn b).2 :: crop none (P.map turn)).length=(crop none (P.map turn)).length+1 := rfl
    by_cases h : shows none b.1=1 <;> by_cases g : shows none b.2.1=1 <;>
      simp only [crop,List.map_cons,h,g,show (turn b).1=b.2.1 from rfl,List.length_cons,ite_true,ite_false] <;> omega

theorem flip_price {f : Signal 5} (h : Strong f) :
    save (mirror f)=save f := by
  obtain ⟨C,p,t,rfl⟩ := h
  have a : (turn (α:=Side))=reorder (firstTwo 1 0).read := rfl
  have m : Panel (C.map turn) := by
    rw [a];exact ordered_panels (firstTwo 1 0) (V:=[C]) (by simpa using p) _ List.mem_cons_self
  have u : Twice (C.map turn) := by
    intro x;rw [a,same_tally];exact t _
  have y := exact_save m u
  have x := exact_save p t
  rw [turn_bit]
  simp only [Greylag.live,List.length_map] at y x
  omega

theorem same_root (h : Start S v) :
    Railbird.base S (fun a => mirror (v a))=Railbird.base S v := by
  unfold Railbird.base total
  apply congrArg List.sum
  exact List.map_congr_left (fun a m => flip_price (h.1 a m))

theorem tag_branch (h : Start S v) (e : Covered S v P) :
    48+Railbird.base S (lower v none)+(crop none P).length≤
      2*(Railbird.base S v+P.length) := by
  have w := tariffs S v P
  rw [silent h,Greylag.four] at w
  have q (a) := Nighthawk.four (start_letter h a) (branch_cover e _)
  have := q 0;have := q 1;have := q 2
  omega

end Ternary.Babbler
