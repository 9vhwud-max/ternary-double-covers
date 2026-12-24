import Ternary.HarrierLetters

/-! The low-rank budget is tight in all eighteen sections at the putative apex. -/
namespace Ternary.Harrier
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

variable {f : Fin d → Fin d}

open Hazel Ibis
open Myrtle
variable {A : List (Box 6)} {B : List (Box 5)}


theorem cut_min (h : Double B)
    (u : (C B 0=0 ∧ C B 1=3) ∨ (C B 0=2 ∧ C B 1=2))
    (z : Skylark.weight B=46) : 10 ≤ C B 2+C B 0 := by
  rcases u with ⟨a,b⟩|⟨a,b⟩
  · obtain ⟨s,p,r⟩ := star h a b
    have t := (matching_bound h a p r).1
    have e := Skylark.weight_scale h
    unfold Skylark.low at e
    by_cases c : C B 2=8
    · have := Ibis.paired h a b c
      omega
    omega
  · have := Avocet.two_two h a b
    omega

theorem Core.tight (H : Core A) (c : C A 2=12) (t : C A 3=20) (e : C A 4=18) :
    Each A (fun B => 10=C B 2+C B 0) := by
  have u := Skylark.joint_weight H.double
  rw [H.a,H.b,c,t,e] at u
  have g := (Skylark.min_weight H.double).mp (by omega)
  apply all_tight (F:=fun _ => 10) (G:=fun B => C B 2+C B 0)
  · intro i v
    exact cut_min (restrict_double H.double i v) (H.cut i v) (g i v)
  · rw [const_sum,cut_add]
    unfold sumCuts; rw [all_axes,all_axes,H.a,H.b,c,t]

theorem Core.cut_sum (H : Core A) (c : C A 2=12) (t : C A 3=20) (e : C A 4=18)
    (i : Fin 6) : sum3 (fun v => C (restrictList A i v) 2)=28 := by
  have u := source_sum A i
  rw [H.a,H.blank] at u
  have q (v : Z) := H.tight c t e i v
  have g (v) : C (restrictList A i v) 2 + sources A i v=10 := by
    rw [src]; exact (q v).symm
  have := g 0; have := g 1; have := g 2
  simp only [sum3] at u ⊢; omega

end Ternary.Harrier
