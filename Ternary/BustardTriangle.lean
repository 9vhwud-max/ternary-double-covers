import Ternary.BustardVisibility

/-! Every two neighbours have full two-coordinate projection. -/
namespace Ternary.Bustard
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
open Fruitcrow
variable {C : List (Box (d+3))} {P Q : List (Box d)}
  {a b : Fin 3} {x : Point d}

theorem visible_pair {i j : Fin d} (p : Panel A) (h : Visible A i j) {c} (m : c∈A) :
    zed (axis c i)=0 := by
  rcases p i with k|⟨v,k⟩
  · exact k c m
  obtain ⟨w,l⟩ : ∃ w : Fin 3, w≠v := by
    by_cases a : v=0
    · exact ⟨1,by omega⟩
    exact ⟨0,Ne.symm a⟩
  obtain ⟨b,y,u,_⟩ := h w 0
  rw [k b y] at u
  simp [Side.hit,l] at u

theorem as_three (p : Panel C) (u : broad C (pivot d) 0)
    (v : broad C (pivot d) (second d)) : Panel3 C := by
  have l := arc_visible p u
  have k := arc_visible p v
  refine ⟨fun c m => visible_pair p (reflect l) m,?_,?_⟩
  · intro c m;obtain ⟨b,n,rfl⟩ := List.mem_map.mp m
    exact visible_pair p (reflect k) n
  intro c m;obtain ⟨b,n,rfl⟩ := List.mem_map.mp m
  obtain ⟨z,t,rfl⟩ := List.mem_map.mp n
  exact visible_pair p l t

theorem visible3 (p : Panel C) (t : Twice C)
    (u : broad C (pivot d) 0) (v : broad C (pivot d) (second d)) :
    Visible C 0 (second d) := by
  have g := as_three p u v
  intro a b
  apply Classical.byContradiction;intro k
  apply square_filled (a:=a) (b:=b) g p t u v
  intro c m
  by_cases e : c.1=.omitOne a
  · exact .inl e
  by_cases r : c.2.1=.omitOne b
  · exact .inr r
  exact False.elim (k ⟨c,m,(side_hits _ _ (Raven.target_pair p m u)).mpr e,
    (side_hits _ _ (Raven.target_pair p m v)).mpr r⟩)

/-- Two different destinations from one trigger fill all nine letter pairs. -/
theorem triangle {i j k : Fin d} (p : Panel A) (t : Twice A)
    (u : broad A i j) (v : broad A i k) (s : j≠k) : Visible A j k := by
  have e : i≠j := by rintro rfl;exact Raven.never_loop _ _ u
  have l : i≠k := by rintro rfl;exact Raven.never_loop _ _ v
  match d with
  | 0 | 1 | 2 => omega
  | d+3 =>
    obtain ⟨R,x,y,z⟩ := three_order e l s
    rw [←y,←z,←order_visible]
    apply visible3 (order_panel R p) (order_twice R t)
    · rw [order_arc,x,y];exact u
    rw [order_arc,x,z];exact v

end Ternary.Bustard
