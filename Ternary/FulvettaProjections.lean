import Ternary.FulvettaSquare

/-! The two auxiliary words preserve the relevant one- and two-column shadows. -/
namespace Ternary.Fulvetta
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open FiberPair Junco Tilia
open scoped Classical
variable {I J K : Ax} {L M A B : Fam} {i j k l : Nat} {a b c : Z} {x y p q : W}

def shadow (I : Ax) (L M : Fam) := ∀ u∈L, ∃ v∈M, Agree I u v

theorem project (e : Split I L J K A B x y) :
    shadow J L (y::A) ∧ shadow J (y::A) L := by
  constructor
  · intro u m
    rcases List.mem_append.mp (e.words.mem_iff.mp m) with g|g
    · exact ⟨u,List.mem_cons_of_mem _ g,fun _ _ => rfl⟩
    exact ⟨y,List.mem_cons_self,e.right _ g⟩
  intro u m
  refine ⟨u,e.words.mem_iff.mpr (List.mem_append.mpr ?_),fun _ _ => rfl⟩
  rcases List.mem_cons.mp m with rfl|q
  · exact .inr e.hy
  exact .inl q

theorem transport_swing (p : shadow J L M) (u : i∈J) (z : swing L i) : swing M i := by
  obtain ⟨v,s,w,t,y⟩ := z
  obtain ⟨v',s',a⟩ := p v s
  obtain ⟨w',t',b⟩ := p w t
  exact ⟨v',s',w',t',by rwa [←a _ u,←b _ u]⟩

theorem transport_edge (p : shadow J L M) (u : i∈J) (v : j∈J) (z : Edge L i j) :
    Edge M i j := by
  intro a b
  obtain ⟨r,m,c,d⟩ := z a b
  obtain ⟨s,n,t⟩ := p r m
  exact ⟨s,n,by rwa [←t _ u],by rwa [←t _ v]⟩

theorem shadows (p : shadow J L M) (q : shadow J M L) :
    rank J L=rank J M ∧ score J L=score J M := by
  constructor
  · apply congrArg List.sum
    apply List.map_congr_left
    intro i u
    simp only [tick,show swing L i ↔ swing M i from ⟨transport_swing p u,transport_swing q u⟩]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i u
  apply congrArg List.sum
  apply List.map_congr_left
  intro j v
  simp only [mark,show Edge L i j ↔ Edge M i j from ⟨transport_edge p u v,transport_edge q u v⟩]

end Ternary.Fulvetta
