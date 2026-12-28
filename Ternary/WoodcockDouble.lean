import Ternary.WoodcockReplace

/-! A minimal list has no singleton column of size two. -/
namespace Ternary.Woodcock
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore HaloAxis HaloLiftAxis KiteFace KiteCore
open OpalMerge
open scoped Classical
variable {d : Nat} {A : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem not_two (h : Minimal A)
    (i : Fin (d+1)) : total A (HaloAxis.flag i) ≠ 2 := by
  intro n
  let f := fun b => decide (flag i b=1)
  let R := A.filter (fun b => !f b)
  have u : (A.filter f).length = 2 := (selected A i).1.trans n
  obtain ⟨a,b,e⟩ : ∃ a b, A.filter f=[a,b] := by
    generalize A.filter f=L at *
    cases L with
    | nil => contradiction
    | cons a L =>
      obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (show L.length=1 by simpa using u)
      exact ⟨a,b,rfl⟩
  have perm : A.Perm (a::b::R) := by
    have t := (List.filter_append_perm f A).symm
    rw [e] at t
    exact t
  have sizeR : R.length+2=A.length := by
    have := perm.length_eq
    simp only [List.length_cons] at this;omega
  have same (x) : hit (shrink a i) x = hit (shrink b i) x := by
    have p : (A.filter f).map (fun b => shrink b i)=HaloLiftAxis.singles A i := (selected A i).2
    rw [e] at p
    have w := LimeFree.evenSingles (A:=A) (fun t => by have := h.1 t;omega) i x
    rw [←p] at w
    simp [tally] at w
    have := hitBit (shrink a i) x;have := hitBit (shrink b i) x;omega
  have one (c) (m : c ∈ [a,b]) : flag i c = 1 := by
    rw [←e] at m
    exact of_decide_eq_true (List.mem_filter.mp m).2
  obtain ⟨x,g⟩ := singleton _ (one a (by simp))
  obtain ⟨y,k⟩ := singleton _ (one b (by simp))
  refine join_cost h i R [] (shrink b i) x y (by simp;omega) ?_
  intro t
  rw [KiteCore.tallyPerm perm]
  change hit a t + (hit b t + tally R t) = _
  rw [Kite.selectAt a t i,Kite.selectAt b t i,g,k,same,Nat.add_mul]
  have z : tally ([] : List (Box (d+1))) t = 0 := rfl
  omega

end Ternary.Woodcock
