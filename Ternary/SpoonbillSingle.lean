import Ternary.SpoonbillBelt

/-! A second triangle would give twin vertices. -/
namespace Ternary.Spoonbill
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
open Peafowl Razorbill
variable {α : Type} {S : Tile α → Prop} {D : Base α} {T : α → α → Bool} {J K : Mask α}
variable {a b c d e i j k l : α} {u v w : Tile α}

/-- No two directed triangles of a retained, bow-free set share an edge. -/
theorem Good.single (q : Good D T J) (f : Round T J a b c) (g : Round T J a b d) :
    c = d := by
  by_cases cd : c = d
  · exact cd
  let M := D.axes.filter fun i => decide (J i = true ∧ Belt T a b i)
  have m (i : α) : i ∈ M ↔ J i = true ∧ Belt T a b i := by simp [M,D.full i]
  have mc := (m c).mpr ⟨f.right,f.bc,f.ca⟩
  have md := (m d).mpr ⟨g.right,g.bc,g.ca⟩
  have cl : Clear T M := by
    intro i j k hi hj hk r
    obtain ⟨yi,x,y⟩ := (m i).mp hi
    obtain ⟨yj,u,v⟩ := (m j).mp hj
    obtain ⟨yk,s,t⟩ := (m k).mp hk
    have bow : Bow T i j k a b := ⟨r,⟨y,f.ab,x⟩,apart q.table v,
      Ne.symm (apart q.table u),apart q.table t,Ne.symm (apart q.table s)⟩
    exact q.safe yi yj yk f.left f.mid bow
  obtain ⟨i,hi,j,hj,ne,w⟩ := source_pair q.table cl mc md cd
  obtain ⟨yi,x,y⟩ := (m i).mp hi
  obtain ⟨yj,u,v⟩ := (m j).mp hj
  apply False.elim
  apply q.table.no_twins q.kept yi yj ne
  intro k hk ki kj
  by_cases n : Belt T a b k
  · exact w k ((m k).mpr ⟨hk,n⟩) ki kj
  · exact q.uniform ⟨⟨f.ab,x,y⟩,f.left,f.mid,yi⟩ ⟨⟨f.ab,u,v⟩,f.left,f.mid,yj⟩ ne hk n

end Ternary.Spoonbill
