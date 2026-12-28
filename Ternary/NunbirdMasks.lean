import Ternary.NunbirdTally

/-! A rank-r panel can be dominated by two to the r masks. -/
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

def stamp (t : Side) (M : List (Box d)) : List (Box (d+1)) := M.map (fun b => (t,b))

theorem stamp_len (M : List (Box d)) (t : Side) : (stamp t M).length=M.length :=
  List.length_map _

theorem stamp_mark (M : List (Box d)) (t : Side) (u) (w) :
    total (stamp t M) (mark (d:=d+1) (u,w))=shows u t * total M (mark w) := by
  induction M with
  | nil => exact (Nat.mul_zero _).symm
  | cons b M ih =>
    change mark (d:=d+1) (u,w) (t,b)+total (stamp t M) (mark (d:=d+1) (u,w))=_
    have r : mark (d:=d+1) (u,w) (t,b)=shows u t*mark w b := peel (t,b) u w
    rw [r,ih,total_cons,Nat.mul_add]

theorem cover_support (h : fits A s) :
    ∃ M : List (Box d), M.length=2^width s ∧
      ∀ b∈A, ∀ w, vol w b≠0 → 1≤total M (mark w) := by
  induction d with
  | zero => exact ⟨[()],rfl,fun b _ w _ => Nat.le_refl 1⟩
  | succ d ih =>
    rw [fits] at h
    obtain ⟨M,n,u⟩ := ih h.2
    have t (b) (m : b∈A) (x : Cut) (w : Window d)
        (p : vol (d:=d+1) (x,w) b≠0) : overlap x b.1≠0 ∧ 1≤total M (mark w) := by
      change overlap x b.1*vol w b.2≠0 at p
      exact ⟨(fun y => p (by rw [y,Nat.zero_mul])),u b.2 (List.mem_map_of_mem m)
        w (fun y => p (by rw [y,Nat.mul_zero]))⟩
    cases v : s.1 with
    | true =>
      refine ⟨stamp (.one 0) M++stamp (.omitOne 0) M,?_,?_⟩
      · simp [stamp_len,width,v,n,Nat.pow_succ,Nat.mul_two]
      rintro b m ⟨x,w⟩ p
      have q : shows x (.one 0)+shows x (.omitOne 0)=1 := by
        cases x with
        | none => rfl
        | some a => exact (by decide : ∀ a, shows (some a) (.one 0)+
                            shows (some a) (.omitOne 0)=1) a
      have y (U R : List (Box (d+1))) (f : Box (d+1) → Nat) :
          total (U++R) f=total U f+total R f := by simp [total]
      rw [y,stamp_mark,stamp_mark,←Nat.add_mul,q,Nat.one_mul]
      exact (t b m x w p).2
    | false =>
      have g := h.1
      rw [ite_eq_right (by simp [v])] at g
      obtain ⟨a,g⟩ := g
      refine ⟨stamp (.one a) M,by simp [stamp_len,width,v,n],?_⟩
      rintro b m ⟨x,w⟩ p
      obtain ⟨j,l⟩ := t b m x w p
      rw [g b m] at j
      have q : shows x (.one a)=1 := by
        cases x with
        | none => exact (by decide : ∀ a, shows none (.one a)=1) a
        | some c => exact (by decide : ∀ c a, overlap (some c) (.one a)≠0 →
                              shows (some c) (.one a)=1) c a j
      rw [stamp_mark,q,Nat.one_mul]
      exact l

end Ternary.Nunbird
