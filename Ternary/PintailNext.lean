import Ternary.PintailJoin

/-! The deletion budget only needs to be multiplied by the remaining number of axes. -/
namespace Ternary.Pintail
open Lower Chart
set_option maxHeartbeats 3510000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
open Treecreeper
variable {X : Path (Fin d)} {j : Fin (d+1)} {u : Cut}
open Broadbill Fernbird
open Weka
variable {i : Fin d} {x : Window d}
open Browncreeper
variable {D Q : List (Box d)} {J K : List (Fin d)} {q r : Nat}
theorem remainder (s : J.Nodup) :
    ∃ K : List (Fin d), K.length=d-J.length ∧ ∀ i, i ∉ J → i∈K := by
  induction J with
  | nil => exact ⟨List.finRange d,by simp,fun i _ => List.mem_finRange i⟩
  | cons i J ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp s
    obtain ⟨K,c,e⟩ := ih b
    refine ⟨K.erase i,?_,?_⟩
    · rw [List.length_erase_of_mem (e _ a),c,List.length_cons];omega
    intro k n
    exact (List.mem_erase_of_ne (fun t => n (List.mem_cons.mpr (.inl t)))).mpr
      (e k (fun m => n (List.mem_cons_of_mem _ m)))

theorem pay (h : Lit A) (s : J.Nodup)
    (b : ∀ i, ¬Stays A D J q i) :
    ∃ P : List (Box d), P.length≤D.length+(d-J.length)*q ∧ Meets A P J := by
  obtain ⟨K,f,t⟩ := remainder s
  obtain ⟨Q,c,g⟩ := join K (fun i _ => b i)
  refine ⟨D++Q,?_,?_⟩
  · rw [List.length_append];rw [f] at c;omega
  intro x z y
  rw [Stilts.append] at y
  apply Classical.byContradiction
  intro w
  obtain ⟨i,p⟩ := h.serves x z
  have a : i ∉ J := fun m => w ⟨i,m,p⟩
  have l := g i (t i a) x ⟨p,by omega,fun k m r => w ⟨k,m,r⟩⟩
  omega

theorem next {b : Nat} (f : Floor J.length b) (h : Lit A) (s : J.Nodup)
    (a : A.length+2*(D.length+(d-J.length)*q)<b*2^(d-J.length)) :
    ∃ i, Stays A D J q i := by
  apply Classical.byContradiction
  intro z
  obtain ⟨P,c,w⟩ := pay h s (fun i g => z ⟨i,g⟩)
  suffices u : b*2^(d-J.length)≤A.length+2*P.length by omega
  have m : J.length≤d := by
    have l := s.length_le_of_subset (l₂:=List.finRange d) (fun _ _ => List.mem_finRange _)
    simpa using l
  generalize e : J.length=r at *
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le m
  rw [Nat.add_sub_cancel_left]
  exact transversal f k (Nat.le_of_eq e) h.balanced w

end Ternary.Pintail
