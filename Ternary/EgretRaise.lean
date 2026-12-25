import Ternary.EgretFork

/-! The six-dimensional five-line exclusion and the next threshold. -/
namespace Ternary.Egret
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel Petrel
open Zinc (Keeps)
open Spruce (tri)
variable {B : List (Box 5)} {A : List (Box 6)} {r s i j a b k l : Fin 6} {v w u : Z}
theorem faces (F : Fork A r s) (f : Frame r s i j a b)
    (m : Mates A i j) (x : ∃ k, Mates A a k) : Mates A a b := by
  obtain ⟨k,n⟩ := x
  have c : k=b := by
    have h := n.right
    have t := n.four
    rcases f.all k with e|e|e|e|e|e <;> subst k
    · have := F.two; omega
    · have := F.three; omega
    · rw [Xij_symm,m.away a f.ja.symm] at t; omega
    · rw [Xij_symm,m.back a f.ia.symm] at t; omega
    · exact (n.ij rfl).elim
    · rfl
  exact c ▸ n

theorem exclude (F : Fork A r s) (t : C A 3=19) : False := by
  by_cases e : ∃ i j, Mates A i j
  · obtain ⟨i,j,m⟩ := e
    have g : r≠i ∧ s≠i ∧ r≠j ∧ s≠j := by
      have := F.two; have := F.three; have := m.left; have := m.right
      grind
    obtain ⟨a,b,f⟩ := complete F.rs g.1 g.2.1 g.2.2.1 g.2.2.2 m.ij
    rcases choose F (F.blank a f.ra.symm f.sa.symm) with x|x
    · rcases choose F (F.blank b f.rb.symm f.sb.symm) with y|y
      · exact noSplit F f m x y t
      · exact noTwo F f.abFlip m (faces F f.abFlip m y) t
    · exact noTwo F f m (faces F f m x) t
  have all (i : Fin 6) (ri : r≠i) (si : s≠i) : Ray A i r := by
    rcases choose F (F.blank i ri.symm si.symm) with x|x
    · exact x
    exact (e ⟨i,x⟩).elim
  have four : ∀ x y : Fin 6, ∃ i j : Fin 6, x≠i ∧ y≠i ∧ x≠j ∧ y≠j ∧ i≠j :=
    by decide +kernel
  obtain ⟨i,j,ri,si,rj,sj,ij⟩ := four r s
  obtain ⟨a,b,f⟩ := complete F.rs ri si rj sj ij
  exact noRays F f (all i ri si) (all j rj sj) (all a f.ra f.sa) (all b f.rb f.sb) t

theorem raise (h : Double A) (a : C A 0=0) (b : C A 1=5) (c : C A 2=8) :
    21≤C A 3 := by
  have := (at_eight h a b c).1
  have := Hazel.mod32 h
  obtain ⟨r,s,F⟩ := fork h a b (by omega)
  have d : C A 3≠19 := exclude F
  omega

end Ternary.Egret
