import Ternary.FulvettaProjections

/-! No interaction crosses the split; both observed counts add exactly. -/
namespace Ternary.Fulvetta
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open FiberPair Junco Tilia
open scoped Classical
variable {I J K : Ax} {L M A B : Fam} {i j k l : Nat} {a b c : Z} {x y p q : W}

theorem across (e : Split I L J K A B x y) (u : i∈J) (v : j∈K) : mark L i j=0 := by
  apply ite_eq_right
  intro k
  obtain ⟨w,m,c,d⟩ := k.2 (y i) (x j)
  rcases List.mem_append.mp (e.words.mem_iff.mp m) with q|q
  · exact d (e.left w q j v)
  exact c (e.right w q i u)

theorem row_keep (e : Split I L J K A B x y) (u : i∈J) :
    total I (mark L i)=total J (mark L i) := by
  have h : total K (mark L i)=0 := by
    rw [show total K (mark L i)=total K (fun _ => 0) from
      congrArg List.sum (List.map_congr_left fun _ v => across e u v),total_const,Nat.zero_mul]
  rw [total_perm e.axes]
  simp only [total,List.map_append,List.sum_append] at h ⊢
  omega

theorem kept (e : Split I L J K A B x y) :
    total J (fun i => total I (mark L i))=score J L :=
  congrArg List.sum (List.map_congr_left fun _ u => row_keep e u)

theorem separate_counts (e : Split I L J K A B x y) :
    rank I L=rank J (y::A)+rank K (x::B) ∧
    score I L=score J (y::A)+score K (x::B) := by
  have g := shadows (project e).1 (project e).2
  have h := shadows (project e.flip).1 (project e.flip).2
  constructor
  · rw [←g.1,←h.1,rank,total_perm e.axes];simp [rank,total]
  rw [←g.2,←h.2,←kept e,←kept e.flip,score,total_perm e.axes]
  simp [total]

end Ternary.Fulvetta
