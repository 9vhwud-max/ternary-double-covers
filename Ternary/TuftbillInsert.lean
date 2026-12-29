import Ternary.YellowcrownDisjoint

/-! Test a product on an arbitrary coordinate and reassemble its point and side. -/
namespace Ternary.Tuftbill
open Lower Chart
set_option maxHeartbeats 4820000
set_option maxRecDepth 4826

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

theorem peel (i : Fin (d+1)) (p : Point (d+1)) :
    ∃ (q : Point d) (v : Fin 3), p=extendAt q i v := by
  induction d with
  | zero =>
    rw [show i=0 by omega]
    exact ⟨(),p.1,by cases p;rfl⟩
  | succ k ih =>
    cases i using Fin.cases with
    | zero => exact ⟨p.2,p.1,rfl⟩
    | succ i =>
      obtain ⟨q,v,r⟩ := ih i p.2
      refine ⟨(p.1,q),v,?_⟩
      change p=(p.1,extendAt q i v)
      rw [←r]
      rfl

theorem together (a : Box d) (p : Point d) (i : Fin (d+1)) (s : Side) (v : Fin 3) :
    hit (extendAt a i s) (extendAt p i v)=s.hit v*hit a p := by
  induction d with
  | zero => rw [show i=0 by omega];rfl
  | succ k ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      change a.1.hit p.1*hit (extendAt a.2 j s) (extendAt p.2 j v)=
        s.hit v*(a.1.hit p.1*hit a.2 p.2)
      rw [ih,Nat.mul_left_comm]

theorem common_value (r : live l m) (i : Fin (d+1)) :
    ∃ v, port (axis l i) (some v)=true ∧ port (axis m i) (some v)=true := by
  obtain ⟨p,h⟩ := r
  obtain ⟨q,v,rfl⟩ := peel i p
  change hit l (extendAt q i v)*hit m (extendAt q i v)≠0 at h
  rw [Roughleg.extension_hit,Roughleg.extension_hit] at h
  obtain ⟨u,w⟩ := Nat.mul_ne_zero_iff.mp h
  have x := (side_bit _ _).resolve_left (Nat.mul_ne_zero_iff.mp u).1
  have y := (side_bit _ _).resolve_left (Nat.mul_ne_zero_iff.mp w).1
  exact ⟨v,by simp [port,x],by simp [port,y]⟩

end Ternary.Tuftbill
