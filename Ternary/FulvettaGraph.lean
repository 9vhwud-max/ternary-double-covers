import Ternary.BowerbirdRepair

/-! Count moving columns and ordered edges on the actual omission words. -/
namespace Ternary.Fulvetta
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open FiberPair Junco Tilia
open scoped Classical
variable {I J K : Ax} {L M A B : Fam} {i j k l : Nat} {a b c : Z} {x y p q : W}

def swing (L : Fam) (i : Nat) := ∃ x∈L, ∃ y∈L, x i≠y i

noncomputable def tick (L : Fam) (i : Nat) : Nat := if swing L i then 1 else 0
noncomputable def mark (L : Fam) (i j : Nat) : Nat := if i≠j ∧ Edge L i j then 1 else 0
noncomputable def rank (I : Ax) (L : Fam) := total I (tick L)
noncomputable def score (I : Ax) (L : Fam) := total I (fun i => total I (mark L i))

theorem strong_tick (h : Alive L i) : tick L i=1 := by
  obtain ⟨u,p,a⟩ := h 0
  obtain ⟨v,q,b⟩ := h 1
  exact ite_eq_left ⟨u,p,v,q,by rw [a,b];decide⟩

theorem rank_all (h : Live I L) : rank I L=I.length := by
  have e : total I (tick L)=total I (fun _ => 1) :=
    congrArg List.sum (List.map_congr_left fun i u => strong_tick (h i u))
  rw [rank,e,total_const,Nat.one_mul]

theorem origin (e : Edge L i j) : swing L i := by
  obtain ⟨x,m,_⟩ := e 0 0
  obtain ⟨y,n,g,_⟩ := e (x i) 0
  exact ⟨x,m,y,n,g.symm⟩

theorem zero_row (e : ¬swing L i) (j : Nat) : mark L i j=0 :=
  ite_eq_right (fun p => e (origin p.2))

theorem zero_col (e : ¬swing L i) (j : Nat) : mark L j i=0 :=
  ite_eq_right (fun p => e (origin p.2.symm))

theorem weak (L : Fam) (i j : Nat) : mark L i j≤tick L j := by
  unfold mark tick
  split
  next e => rw [ite_eq_left (origin e.2.symm)];exact Nat.le_refl _
  exact Nat.zero_le _

end Ternary.Fulvetta
