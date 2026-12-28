import Ternary.NunbirdMissing

/-! Exact price on every projection testing all pair positions. -/
namespace Ternary.Nunbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow
variable {P : List (Box 3)} {V : List (List (Box 3))}
open Fruitcrow
variable {s : Pattern d}

def points : (d : Nat) → Pattern d
  | 0 => ()
  | d+1 => (true,points d)

theorem full (h : fits A s) (p : Twice A) :
    2*sumAt (points d) (bit A)=2^width s*A.length := by
  induction d with
  | zero =>
    have t := high_empty_dim p
    exact (Nat.two_mul _).trans ((t.trans (Nat.one_mul _).symm))
  | succ d ih =>
    rw [fits] at h
    have k := h.1
    change 2*sumAt (points (d+1)) (sheet A high)=_
    split at k
    · next e =>
      have y (a : Fin 3) := ih (sub_fits h.2 (crop_row A (some a))) (project_twice p a)
      have u := crop_len A
      rw [Greylag.four,pair_nil k,List.length_nil,Nat.add_zero] at u
      change 2*(sumAt (points d) (cut (sheet A high) (some 0))+
        sumAt (points d) (cut (sheet A high) (some 1))+
        sumAt (points d) (cut (sheet A high) (some 2)))=_
      rw [fixed,fixed,fixed,Nat.mul_add,Nat.mul_add]
      change 2*sumAt (points d) (bit (crop (some 0) A))+
          2*sumAt (points d) (bit (crop (some 1) A))+
          2*sumAt (points d) (bit (crop (some 2) A))=_
      rw [y,y,y,←Nat.mul_add,←Nat.mul_add,u,width,ite_eq_left e,Nat.pow_succ,Nat.mul_assoc]
    next e =>
      obtain ⟨a,t⟩ := k
      have v := project_twice p a
      rw [singleton_row t] at v
      have g : (Row A).length=A.length := List.length_map _
      rw [singleton t _ high rfl,width,ite_eq_right e,←g]
      exact ih h.2 v

theorem below (h : fits A s) (p : Twice A) (z : Pattern d)
    (e : agree s z (points d)) :
    2*sumAt z (bit A)=2^width s*A.length :=
  (congrArg (fun n => 2*n) (invariant h e high rfl)).trans (full h p)

end Ternary.Nunbird
