import Ternary.WhimbrelDirection

/-! A three-edge detour forces one absent physical chord. -/
namespace Ternary.Whimbrel
open Lower Chart
set_option maxHeartbeats 3920000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}
theorem disjoint {a b c r : Side} {i : Fin 3} (m : mode a b=some i)
    (w : On b c none) (f : ¬ On b c (some i))
    (v : On b r none) (g : ¬ On b r (some i))
    (u : On c r none) : ¬(Touch a c ∧ Touch a r) := by
  cases a with
  | one j => contradiction
  | omitOne j =>
    cases b with
    | one k => contradiction
    | omitOne k =>
      revert m w f v g u
      cases c with
      | one l | omitOne l =>
        cases r with
        | one n | omitOne n => revert i j k l n;decide +kernel

theorem collide (w : Change a b x y)
    (i : Mark b c x) (j : Mark c r x) (k : Mark s r x)
    (p : ¬Mark b c y) (q : ¬Mark s r y)
    (l : Mark b s y) (n : ¬Mark b s x) : ¬(Can a c ∧ Can a r) := by
  obtain ⟨f,t,m,H,u,v⟩ := w
  have z : f b=f s := same (v b s l).1 (fun a => n ((v b s l).2 a))
  have o := u s r k
  rw [← z] at o
  have d := disjoint m (u b c i).1 (fun a => p ((u b c i).2 a))
    o.1 (fun a => q (o.2 a)) (u c r j).1
  exact fun g => d ⟨H a c g.1,H a r g.2⟩

end Ternary.Whimbrel
