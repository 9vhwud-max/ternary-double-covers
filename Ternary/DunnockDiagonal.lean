import Ternary.DunnockFloor

/-! Transfer the energy to all ordered triples, including repetitions. -/
namespace Ternary.Dunnock
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Plover Heron Pine Auk Eider Dotterel Flamingo Gallinule
open Blackcap Cassowary

variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
  {i j k : Fin d} {x y z : Ink}
open Skua
variable (P : Field L J)

theorem rim_once (hi : i∈J) :
    2*P.sum (fun w => rim L w i) ≤ P.sum (halfAt L) := by
  have u : P.sum (fun w => 2*rim L w i+lit L w*live L w i)≤P.sum (lit L) :=
    P.transfer hi (fun _ h => Hoatzin.plain h hi)
  have t : P.sum (lit L) ≤ P.sum (halfAt L) := by
    apply P.le
    intro w hw
    have := twice hw.exactCover w
    unfold lit; split <;> omega
  rw [P.add,P.mul] at u
  omega

theorem cost_one (hi : i∈J) (hj : j∈J) (hk : k∈J) :
    P.sum (asking L) ≤ P.sum (fun w => bid L w i j k)+515126*P.sum (halfAt L) := by
  have h := P.le (fun _ p => at_bid p i j hk)
  simp only [P.add,P.mul] at h
  have := rim_once P hi
  have := rim_once P hj
  omega

def repeatMark (_i j k : Fin d) := if k=j then 1 else 0

def repeats (i j k : Fin d) := cycle3 repeatMark i j k

theorem repetitions (i j k : Fin d) : 0<repeats i j k ↔ i=j ∨ i=k ∨ j=k := by
  unfold repeats cycle3 repeatMark
  split <;> split <;> split <;> grind

theorem price_three (hi : i∈J) (hj : j∈J) (hk : k∈J) :
    3*P.sum (asking L) ≤ P.sum (fun w => cycle3 (bid L w) i j k)+
      repeats i j k * (1545378*P.sum (halfAt L)) := by
  by_cases e : i=j ∨ i=k ∨ j=k
  · have hb := Nat.mul_le_mul_right (1545378*P.sum (halfAt L)) ((repetitions i j k).mpr e)
    have := cost_one P hi hj hk
    have := cost_one P hj hk hi
    have := cost_one P hk hi hj
    simp only [cycle3,P.add]
    omega
  have a := P.le (fun _ h => separated h hi hj hk (by grind) (by grind) (by grind))
  simp only [on_three,P.mul,P.shift k hk,P.shift j hj,P.shift i hi] at a
  omega

theorem repeat_sum (h : J.Nodup) : tripleTotal J repeats=3*J.length^2 := by
  have e : tripleTotal J repeatMark=J.length^2 := by
    have a (i : Fin d) : total J (fun j => total J (repeatMark i j)) =
        total J (fun _ => 1) :=
      equal_on J fun j hj => delta_list h hj 1
    simp only [tripleTotal,a,total_const]; grind
  exact (cycles J repeatMark).trans (congrArg (3*·) e)

noncomputable def prices (L : List (Box d)) (J : List (Fin d)) (v : Window d) :=
  tripleTotal J (bid L v)

theorem aggregate :
    J.length^3*P.sum (asking L) ≤ P.sum (prices L J)+
      1545378*J.length^2*P.sum (halfAt L) := by
  have z := total_le J _ _ fun i hi => total_le J _ _ fun j hj =>
    total_le J _ _ fun k hk => price_three P hi hj hk
  have e : P.sum (fun w => tripleTotal J (cycle3 (bid L w)))=3*P.sum (prices L J) := by
    simp only [cycles,P.mul]
    rfl
  have u : tripleTotal J repeats=3*J.length^2 := repeat_sum P.nodup
  simp only [tripleTotal,P.swap] at e
  unfold tripleTotal at u
  simp only [total_plus,total_const,scale_back] at z
  rw [e,u] at z
  grind

end Ternary.Dunnock
