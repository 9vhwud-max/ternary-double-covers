import Ternary.AntwingPaired

/-! Adjacent profiles require disjoint singleton witnesses. -/
namespace Ternary.Pipette
open Cycle Lift
set_option maxHeartbeats 6770000
set_option maxRecDepth 6776

open Rustywing Amberwing Greenbrow Nightbird Emutail Rosetail Sandwing Windhover Dryad Cloudwing Blossomwing Dodo
open Stonebird Goldwing Waterdove Chinwing Plumelet Skyrunner Antwing
variable {d : Nat} {L : List Tile} {b : Tile} {x y : Pt}


def Rim (d i j k : Nat) := i=d-1 ∨ j=d-1 ∨ k=d-1

theorem point_needed (v : Close d L) {i j k : Nat} (e : i+j+k=d) (w : Rim d i j k)
    (g : x∈words d i j k) (h : value d L i j k < 2) :
    ∃ B∈L, ¬Canonical B ∧ inc B x=1 ∧ rank B=0 := by
  have p := histogram e x g
  obtain ⟨B,l,u,n,r⟩ := found v e p h
  have m : x.length=d := by rw [←point_counts,p.1,p.2.1,p.2.2,e]
  have t := v.dim
  refine ⟨B,l,n,u,?_⟩
  rcases w with q|q|q
  · exact fixed_near (by omega) (a:=0) (by rw [p.1]; omega) u n r
  · exact fixed_near (by omega) (a:=1) (by rw [p.2.1]; omega) u n r
  · exact fixed_near (by omega) (a:=2) (by rw [p.2.2]; omega) u n r

theorem rim_ways {i j k : Nat} (t : 6≤d) (e : i+j+k=d) (w : Rim d i j k) :
    d ≤ ways d i j k := by
  unfold Rim at w
  exact nonconstant e (by omega) (by omega) (by omega)

theorem together (v : Close d L) {i j k a b c : Nat}
    (p : i+j+k=d) (q : a+b+c=d) (u : Rim d i j k) (w : Rim d a b c)
    (f : ¬(i=a ∧ j=b ∧ k=c)) (z : value d L i j k = value d L a b c) :
    value d L i j k = 2 := by
  have r := at_profile v p
  by_cases h : value d L i j k < 2
  · let X := words d i j k ++ words d a b c
    have j0 : X.Nodup := by
      apply List.nodup_append.mpr
      refine ⟨unique_words _ _ _ _,unique_words _ _ _ _,?_⟩
      intro x l y m eq
      subst y
      have s := histogram p x l
      have t := histogram q x m
      unfold Profile at s t
      omega
    have y : ∀ x∈X, ∃ B∈L, ¬Canonical B ∧ inc B x=1 ∧ rank B=0 := by
      intro x l
      rcases List.mem_append.mp l with k|k
      · exact point_needed v p u k h
      · exact point_needed v q w k (by omega)
    have k : X.length ≤ (L.map irregular).sum := by
      apply inject j0
      intro x l
      obtain ⟨B,g,n,h',m⟩ := y x l
      exact ⟨B,g,n,h',fun _ _ h => fixed m h' h⟩
    simp only [X,List.length_append,total] at k
    have a' := rim_ways v.dim p u
    have b' := rim_ways v.dim q w
    have c' := v.short
    omega
  omega

end Ternary.Pipette
