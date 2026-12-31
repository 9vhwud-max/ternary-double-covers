import Ternary.FinchletLabels

/-! Permutation classification and the linear gap. -/
namespace Ternary.Finchlet
open Cycle Lift
set_option maxHeartbeats 6790000
set_option maxRecDepth 6796

open Rustywing Amberwing Greenbrow Nightbird Emutail Rosetail Sandwing Windhover Dryad Cloudwing Blossomwing Dodo
open Stonebird Goldwing Waterdove Chinwing Plumelet Skyrunner Antwing Pipette Goldbird
variable {d : Nat} {L : List Tile} {b : Tile} {x y : Pt}




theorem at_single (n : 1≤d) {i : Hue} (u : Uniform i d b) (a : Hue) :
    (rows (Gliderwing.cuts a d)).count b = if i=a then 1 else 0 := by
  by_cases p : i=a
  · subst a; simp [once u]
  have k : ¬Uniform a d b := fun q => p (unique_label n u q)
  rw [outside k,ite_eq_right p]

theorem at_both (n : 1≤d) {i : Hue} (u : Uniform i d b) (a c : Hue) :
    (rows (doubled a c d)).count b = copies a c i := by
  have e : rows (doubled a c d) =
      rows (Gliderwing.cuts a d) ++ rows (Gliderwing.cuts c d) := by
    simp only [doubled,rows,List.map_append]
  rw [e,List.count_append,at_single n u,at_single n u]
  rfl

theorem agree (v : Close d L) {a c : Hue} (p : ∀ i, freq d L i 0 = copies a c i)
    (b : Tile) : L.count b = (rows (doubled a c d)).count b := by
  have t := v.dim
  by_cases m : b.length=d ∧ Canonical b
  · obtain ⟨x,l,h⟩ := inhabit b
    obtain ⟨i,f⟩ := Sandwing.unique m.2 h
    have e := l.trans m.1
    have j := List.count_le_length (a:=i) (l:=x)
    rw [f,frequency v.sym e,uniform_freq v i _ (by omega),
      p,at_both (by omega) (uniform_paint (a:=i) e)]
  have k : b∉L := fun q => m ⟨v.cover.1 b q,only v q⟩
  have z (i : Hue) : ¬Uniform i d b := fun q => m ⟨q.1,i,q.2⟩
  have e : rows (doubled a c d) =
      rows (Gliderwing.cuts a d) ++ rows (Gliderwing.cuts c d) := by
    simp only [doubled,rows,List.map_append]
  rw [List.count_eq_zero_of_not_mem k,e,List.count_append,outside (z a),outside (z c)]

theorem classify (v : Close d L) :
    ∃ a c : Hue, L.Perm (rows (doubled a c d)) := by
  obtain ⟨a,c,p⟩ := pick_labels v
  exact ⟨a,c,by_count (agree v p)⟩

theorem gap {A : List (Box d)} (t : 6≤d) (x : Double A) (y : Symmetric (rows A)) :
    (A.length = 2*2^d ∧ ∃ a c : Hue, (rows A).Perm (rows (doubled a c d))) ∨
    2*2^d+d ≤ A.length := by
  by_cases m : 2*2^d+d ≤ A.length
  · exact Or.inr m
  have w : (rows A).length < 2*2^d+d := by rw [count_rows]; omega
  obtain ⟨a,c,p⟩ := classify (of_small t (of_cover x) y w)
  have e := p.length_eq
  rw [count_rows,count_rows,size_two] at e
  exact Or.inl ⟨e,a,c,p⟩

end Ternary.Finchlet
