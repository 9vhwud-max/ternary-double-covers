import Ternary.CrestedhawkSeparate

/-! Three two-entry decompositions with the very same tail parity. -/
namespace Ternary.Crestedhawk
open Lower Chart
set_option maxHeartbeats 4800000
set_option maxRecDepth 4806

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

theorem totals (q : G.Perm (triad A B C)) (i : Fin 3) :
    orders G (some i)=(Side.omitOne 0).hit i*A.length+
      ((Side.omitOne 1).hit i*B.length+(Side.omitOne 2).hit i*C.length) := by
  have t : orders G (some i)=orders (triad A B C) (some i) :=
    (q.filter (fun b : Box (d+1) => port b.1 (some i))).length_eq
  rw [t,triad,order_sum,order_sum,order_lift,order_lift,order_lift,
    physical,physical,physical]

theorem pairs_of_four (e : orders G none=0) (n : ∀ i, orders G (some i)=4) :
    ∃ a b c r s t : Box d, G.Perm (triad [a,b] [c,r] [s,t]) := by
  obtain ⟨A,B,C,q⟩ := separate e
  have u := (totals q 0).symm.trans (n 0)
  have v := (totals q 1).symm.trans (n 1)
  have w := (totals q 2).symm.trans (n 2)
  simp [Side.hit] at u v w
  have two_entries (V : List (Box d)) (h : V.length=2) : ∃ a b, V=[a,b] := by
    match V with
    | [a,b] => exact ⟨a,b,rfl⟩
    | [] | [_] | _::_::_::_ => simp at h
  obtain ⟨a,b,x⟩ := two_entries A (by omega)
  obtain ⟨c,r,y⟩ := two_entries B (by omega)
  obtain ⟨s,t,z⟩ := two_entries C (by omega)
  exact ⟨a,b,c,r,s,t,by rwa [←x,←y,←z]⟩

theorem at_point (A B C : List (Box d)) (i : Fin 3) (p : Point d) :
    tally (triad A B C) (i,p)=(Side.omitOne 0).hit i*tally A p+
      ((Side.omitOne 1).hit i*tally B p+(Side.omitOne 2).hit i*tally C p) := by
  have j (X Y : List (Box (d+1))) : tally (X++Y) (i,p)=tally X (i,p)+tally Y (i,p) :=
    Ploverling.plus X Y (fun a => hit a (i,p))
  rw [triad,j,j,pin_mass,pin_mass,pin_mass]

theorem colours (h : CometCore.Twice (triad A B C)) (p : Point d) :
    (tally A p+tally B p=0 ∨ tally A p+tally B p=2) ∧
    (tally A p+tally C p=0 ∨ tally A p+tally C p=2) ∧
    (tally B p+tally C p=0 ∨ tally B p+tally C p=2) := by
  have u := h (0,p)
  have v := h (1,p)
  have w := h (2,p)
  simp [at_point,Side.hit] at u v w
  exact ⟨by omega,by omega,by omega⟩

theorem common_parity (h : CometCore.Twice (triad A B C)) (p : Point d) :
    tally A p%2=tally B p%2 ∧ tally A p%2=tally C p%2 := by
  obtain ⟨u,v,_⟩ := colours h p
  omega

end Ternary.Crestedhawk
