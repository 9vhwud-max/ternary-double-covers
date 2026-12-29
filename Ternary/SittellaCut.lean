import Ternary.SandgrouseCut

/-! A marked edge cannot be the unique edge crossing a cut of a hole. -/
namespace Ternary.Sittella
open Lower Chart
set_option maxHeartbeats 4040000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Indigochick Fruitdove Longbill Fantailshrike Desertlark Gyrfalcon Trumpeter Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}

variable {z q : Window d} {j k : Fin d}
variable {E B : Window d → Prop} {g : Window d → Box d}
theorem cut (h : CometCore.Twice L) (n : count L x=0)
    (q : L.Perm (a::b::A)) (m : Mark a b x)
    (P : Box d → Nat) (r : ∀ t, P t≤1) (k : P a≠P b)
    (i : ∀ t∈A, Mark a t x → P a=P t)
    (j : ∀ t∈A, Mark b t x → P b=P t)
    (v : ∀ s∈A, ∀ t∈A, Mark s t x → P s=P t) : False := by
  let f := CometInd.repair P x
  have g : charge P L x=0 := by
    have e (b) (y : b∈L) : P b * oddHit x b=0 := by
      have l : oddHit x b≤count L x := member _ y
      rw [show oddHit x b=0 by omega,Nat.mul_zero]
    unfold charge
    rw [sum_eq e,total_const];simp
  have u := Sandgrouse.cut h P r x
  have sym (a b) : f a b=f b a := by
    simp [f,CometInd.repair,(show P a=P b ↔ P b=P a from eq_comm),litSwap x a b]
  have same (a b) (t : Mark a b x → P a=P b) : f a b=lit x a b := by
    by_cases w : Mark a b x
    · simp [f,CometInd.repair,t w]
    have := bit x a b
    unfold Mark at w
    simp [f,CometInd.repair,show lit x a b=0 by omega]
  rw [g,pairs_perm q f sym,duos,total_cons,duos] at u
  rw [count_perm q,duos,total_cons,duos] at u
  have ab : f a b=0 := by simp [f,CometInd.repair,k]
  rw [ab,sum_eq (fun c y => same _ _ (i c y)),sum_eq (fun c y => same _ _ (j c y)),
    pairs_eq (fun s y t z => same _ _ (v s y t z))] at u
  change (0+(0+total A (lit x a)+(total A (lit x b)+duos A (lit x))))%2=
    (lit x a b+total A (lit x a)+(total A (lit x b)+duos A (lit x)))%2 at u
  unfold Mark at m
  omega

end Ternary.Sittella
