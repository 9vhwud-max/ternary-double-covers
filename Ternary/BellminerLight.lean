import Ternary.BellminerEdges

/-! An adjacent two and four are compulsory at small room. -/
namespace Ternary.Bellminer
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Wagtail Ibis Wattlebird Bushlark

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {f : Fin d → Fin d}

theorem light_pair (hd : 6≤d) (ev : d%2=0) (H : Hub L s o) (F : Routing L s f)
    (c : 2*d+3≤C L 2) (b : plane (room L s f)<16) :
    ∃ i j, i≠s ∧ j≠s ∧ Xij L i j=2 := by
  apply Classical.byContradiction; intro e
  have p : plane (fun i j => Xij L i j+2*solo s f i j) ≤
      plane (fun i j => 2*votes s f i j+2*(room L s f i j/2)) :=
    sumI_mono (fun i => sumI_mono (fun j => sparse_entry hd H F i j (fun z => e ⟨i,j,z⟩)))
  rw [plane_sum,plane_sum,plane_mul,plane_mul,plane_mul,vote_total] at p
  have := solo_two ev hd F
  have := save_halves L s f
  have : plane (Xij L)=2*C L 2 := sum_Xij L
  omega

theorem aim_four (hd : 6≤d) (H : Hub L s o) (F : Routing L s f)
    (x : i≠s) :
    Xij L i (f i)=4 ∨ 4≤room L s f i (f i) := by
  have y := (F i x).heavy
  by_cases u : Xij L i (f i)=4
  · exact .inl u
  exact .inr (cost4 hd H F i (f i) (by omega))

theorem crossing24 (hd : 6≤d) (ev : d%2=0) (H : Hub L s o) (F : Routing L s f)
    (c : 2*d+3≤C L 2) (b : plane (room L s f)<16) :
    ∃ i j k, Distinct i j k ∧ Xij L i j=2 ∧ Xij L j k=4 := by
  obtain ⟨i,j,u,v,p⟩ := light_pair hd ev H F c b
  have ij : i≠j := by intro e; simp [e,Xij] at p
  have a : f i≠j := by intro e; have t := (F i u).heavy; rw [e] at t; omega
  have g : Xij L j i=2 := (Xij_symm L j i).trans p
  have l : f j≠i := by intro e; have t := (F j v).heavy; rw [e] at t; omega
  have x := (F i u).ne
  have y := (F j v).ne
  rcases aim_four hd H F u with e|e
  · exact ⟨j,i,f i,⟨ij.symm,a.symm,x⟩,g,e⟩
  rcases aim_four hd H F v with w|w
  · exact ⟨i,j,f j,⟨ij,l.symm,y⟩,p,w⟩
  have := two_edges L s f x y ⟨.inl ij,.inr a⟩
  omega

end Ternary.Bellminer
