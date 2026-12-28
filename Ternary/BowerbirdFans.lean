import Ternary.BowerbirdBalance

/-! A panel opening two destinations spends at least four before the star. -/
namespace Ternary.Bowerbird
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
open Nighthawk
variable {V : List (List (Box d))} {B : List (Box d)} {a b : Box d}
  {x y : Fin d}
open Bustard
variable {G : List (List (Box (d+1)))} {u v : Fin d}

def Fan (C : List (Box d)) (i : Fin d) : Prop :=
  ∃ j k, j≠k ∧ broad C i j ∧ broad C i k

noncomputable def active (C : List (Box d)) (i : Fin d) : Nat :=
  if Fan C i then 1 else 0

noncomputable def ray (C : List (Box d)) (i j : Fin d) : Nat :=
  if Fan C i ∧ broad C i j then 1 else 0

noncomputable def countAt (V : List (List (Box d))) (i : Fin d) :=
  total V (fun C => active C i)

noncomputable def reach (V : List (List (Box d))) (i j : Fin d) :=
  total V (fun C => ray C i j)

theorem fan_price (p : Panel A) (t : Twice A) (i : Fin d) :
    oneStar A i+4*active A i≤fee A := by
  by_cases h : Fan A i
  · rw [active,ite_eq_left h]
    obtain ⟨j,_,_,u,_⟩ := h
    have q : PairsAt A i := (p i).resolve_right (by
      rintro ⟨v,l⟩
      obtain ⟨b,m,r,_⟩ := u 0 (.one 0)
      rw [l _ m] at r;contradiction)
    have z := Raven.length_six u
    rw [oneStar,pin,ite_eq_left q,Nat.zero_mul,Nat.zero_add,fee]
    have y : Greylag.live A≤1 := by unfold Greylag.live;split <;> omega
    unfold variesAt;split <;> omega
  rw [active,ite_eq_right h,Nat.mul_zero,Nat.add_zero]
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    let R := forceAt (Bustard.identity (d+1)) 0 i
    have y : R.read 0=i := placed _ _ _
    have f := order_panel R p
    have g := order_twice R t
    have q := Babbler.star_price (f:=bit (A.map (reorder R.read))) (.inl ⟨_,f,g,rfl⟩)
    rw [star_fee f g,shift_star,y] at q
    have e := exact_save f g
    simp only [fee,Greylag.live,List.length_map] at e ⊢
    omega

theorem fan_bound (h : Regular V) (i : Fin d) :
    sidePrice V i+4*countAt V i≤wallet V := by
  unfold wallet sidePrice countAt
  rw [←total_scale,←total_plus]
  exact total_le _ _ _ (fun C m => fan_price (h.panel C m) (twice h m) i)

end Ternary.Bowerbird
