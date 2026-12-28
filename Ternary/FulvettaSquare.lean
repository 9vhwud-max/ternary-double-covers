import Ternary.FulvettaGraph

/-! Bound the edge count by the moving square and delete idle axes. -/
namespace Ternary.Fulvetta
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open FiberPair Junco Tilia
open scoped Classical
variable {I J K : Ax} {L M A B : Fam} {i j k l : Nat} {a b c : Z} {x y p q : W}

theorem rank_row (u : i∈I) (L : Fam) :
    total I (mark L i)+tick L i≤rank I L*tick L i := by
  by_cases e : swing L i
  · have a : tick L i=1 := ite_eq_left e
    have b : mark L i i=0 := ite_eq_right (fun h => h.1 rfl)
    rw [a,Nat.mul_one,rank,total_perm (bring u),total_perm (bring u) (tick L),
      total_cons,total_cons,a,b]
    have := total_le (I.erase i) _ _ (fun j _ => weak L i j)
    omega
  have a : tick L i=0 := ite_eq_right e
  rw [show mark L i=(fun _ => 0) from funext (zero_row e),total_const,a];omega

theorem rank_square (I : Ax) (L : Fam) :
    score I L+rank I L≤rank I L*rank I L := by
  have e := total_le I _ _ (fun i h => rank_row h L)
  rw [total_plus,total_scale] at e
  exact e

theorem invariant (q : I.Perm J) (L : Fam) :
    score I L=score J L := by
  rw [score,score,total_perm q]
  exact congrArg List.sum (List.map_congr_left fun _ _ => total_perm q _)

theorem discard (u : i∈I) (v : Constant L i a) :
    rank I L=rank (I.erase i) L ∧ score I L=score (I.erase i) L := by
  have k : ¬swing L i := by
    rintro ⟨x,f,y,g,t⟩;exact t ((v x f).trans (v y g).symm)
  have t : tick L i=0 := ite_eq_right k
  have p := bring u
  constructor
  · rw [rank,total_perm p,total_cons,t,Nat.zero_add];rfl
  rw [invariant p,score,total_cons,show mark L i=(fun _ => 0) from funext (zero_row k),
    total_const,Nat.zero_mul,Nat.zero_add]
  simp only [score,total_cons,zero_col k,Nat.zero_add]

end Ternary.Fulvetta
