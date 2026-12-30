import Ternary.RicebirdGlobal

/-! Odd marks of every mask, with the all-pair correction. -/
namespace Ternary.Ricebird
open Lower Chart
set_option maxHeartbeats 5350000
set_option maxRecDepth 5356

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {e f : Sheet d} {b c : Box d} {A D M : List (Box d)}
  {B : List (Box (d+1))} {V : List (List (Box d))} {w : Window d}
open Rockthrush
open Pitohui
open Starchaser
open Moonbird
open Humminghawk
open Dawncaller
open Snowcap

def pureFlag (b : Box d) : Nat := if pairs b=d then 1 else 0

theorem mask_charge (b : Box d) :
    2*scan (Goldcrest.free d) true (dots b)+2^d*pureFlag b=2^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have t := lanes (dots b.2)
    rw [show census 1 1 (dots b.2)=2^d from unit_marks b.2] at t
    rw [dots_split,Nat.pow_succ]
    cases q : b.1 with
    | one a =>
      have p : pureFlag b=0 := by
        have := pairs_le b.2
        simp [pureFlag,pairs,q,show pairs b.2≠d+1 by omega]
      have g : ∀ v, letters none (.one v)=1 ∧ shows none (.one v)=1 := by decide
      rw [p,Goldcrest.free]
      simp only [port,(g a).1,(g a).2,Bool.not_true,Nat.one_mul,Nat.mul_zero]
      omega
    | omitOne a =>
      have p : pureFlag b=pureFlag b.2 := by simp [pureFlag,pairs,q]
      have g : ∀ v, letters none (.omitOne v)=2 ∧ shows none (.omitOne v)=0 := by decide
      have := ih b.2
      rw [p,Goldcrest.free,Nat.mul_right_comm (2^d) 2]
      simp only [port,(g a).1,(g a).2,Nat.mul_zero,Nat.zero_mul]
      omega

theorem mask_list (M : List (Box d)) :
    2*scan (Goldcrest.free d) true (fun w => total M (mark w))+
      2^d*total M pureFlag=2^d*M.length := by
  induction M with
  | nil => simp [total,scan_zero]
  | cons b M ih =>
    have h := mask_charge b
    unfold dots at h
    simp only [total_cons,scan_add,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

end Ternary.Ricebird
