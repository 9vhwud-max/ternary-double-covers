import Ternary.HelmetshrikeReclaim

/-! Costs and physical multiplicities after filling a vacant letter. -/
namespace Ternary.Helmetshrike
open Lower Chart
set_option maxHeartbeats 4930000
set_option maxRecDepth 4936

open scoped Classical
open Chart.Step CometInd Coucal Ploverling
variable {d k : Nat} {a b c : Box d} {A B C L M : List (Box d)}
variable {s t u : Side} {v : Fin 3} {G : List (Box (d+1))}
open Duskywing
open Nightowl
variable {x y : Option (Fin 3)}
open Gouldian Active
open Parrotfinch
open Jackalhawk
open Crestedhawk
open Yellowcrown
variable {i : Fin (d+1)} {l m n r : Box (d+1)}

open Tuftbill
variable {w : Side} {f : Box d}
open Leaflove
open Halfcollar
open Rivertern
open Blackbun
open Yellowfront
open Oriolefinch
open Woodshrike
variable {j o : Fin 3} {N : List (Box d)}
open Malimbe
variable {D : Nat} {F : Box d → Box D}
open Brushfinch

theorem star_on_new (e : orders G (some j)=0) (p : Point d) :
    tally (G.map (fill j)) (j,p)=tally (projected G none) p := by
  induction G with
  | nil => rfl
  | cons b G ih =>
    have w := (side_rules j j b.1 (void_at e (.head _))).1
    rw [next_order] at e
    rw [contribution]
    change (fillSide j b.1).hit j*hit b.2 p+tally (G.map (fill j)) (j,p)=_
    rw [w,ih (by omega)]

theorem fill_twice (h : CometCore.Twice G) (e : orders G (some j)=0)
    (t : CometCore.Twice (projected G none)) : CometCore.Twice (G.map (fill j)) := by
  rintro ⟨v,p⟩
  by_cases f : v=j
  · subst v
    rw [star_on_new e]
    exact t p
  have m := mapped G (fill j) (v,p) (v,p) (by
    intro b g
    change b.1.hit v*hit b.2 p=(fillSide j b.1).hit v*hit b.2 p
    rw [(side_rules j v _ (void_at e g)).2.1 f])
  have q := h (v,p)
  rwa [m] at q

theorem cost_fill (G : List (Box (d+1))) (j : Fin 3) :
    total (G.map (fill j)) thin+orders G none=total G thin := by
  induction G with
  | nil => rfl
  | cons b G ih =>
    have k : thin (fill j b)=thin b.2 := by
      change val (fillSide j b.1) none+thin b.2=thin b.2
      cases b.1 <;> exact Nat.zero_add _
    rw [List.map_cons,total_cons,total_cons,k,next_order,thin_head b]
    omega

theorem fixed_star (h : CometCore.Twice G) (u : 0<orders G none) (f : Fixed G) :
    ∃ j, orders G (some j)=0 ∧ CometCore.Twice (projected G none) := by
  obtain ⟨s,A,rfl⟩ := f
  rw [order_lift] at u
  cases s with
  | omitOne i => simp [val,port] at u
  | one i =>
    have t : ∃ j : Fin 3, i≠j := by
      have x : ∀ l : Fin 3, ∃ j, l≠j := by decide +kernel
      exact x i
    obtain ⟨j,k⟩ := t
    refine ⟨j,by simp [order_lift,val,port,Side.hit,Ne.symm k],?_⟩
    have w : projected (Nightowl.lift (.one i) A) none=A := by
      clear h u
      induction A with
      | nil => rfl
      | cons a A ih =>
        change a::projected (Nightowl.lift (.one i) A) none=a::A
        rw [ih]
    rw [w]
    exact twice_strip h

end Ternary.Helmetshrike
