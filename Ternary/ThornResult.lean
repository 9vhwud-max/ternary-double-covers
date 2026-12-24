import Ternary.ThornFrame

/-! Rank rigidity in dimension five. -/
namespace Ternary.Thorn
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar Quill
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096


variable {L : List (Box 5)}

theorem minimum_table (h : Double L) (m : L.length=41) :
    ∃ s i j k l v, Five s i j k l ∧ Marked (L.map (arrange s i j k l)) v ∧
      matrix (L.map (arrange s i j k l))=wished := by
  obtain ⟨s,i,j,k,l,v,f,t⟩ := mark h m
  exact ⟨s,i,j,k,l,v,f,t,t.collapse⟩

theorem minimum_hist (h : Double L) (m : L.length=41) : hist L=⟨0,3,16,4,12,6⟩ := by
  obtain ⟨s,i,j,k,l,_,f,_,e⟩ := minimum_table h m
  have g := congrArg Mat.ranks e
  simp only [matrix,gather_hist,hist,ordered_ranks f] at g
  exact g

/-- The rank enumerator of every five-dimensional minimum. -/
theorem minimum_ranks (h : Double L) (m : L.length=41) :
    C L 0=0 ∧ C L 1=3 ∧ C L 2=16 ∧ C L 3=4 ∧ C L 4=12 ∧ C L 5=6 := by
  simpa only [hist,Counts.mk.injEq] using minimum_hist h m

theorem minimum_marks (h : Double L) (m : L.length=41) : Quill.marks L=125 := by
  obtain ⟨_,b,c,d,e,f⟩ := minimum_ranks h m
  rw [Quill.marks,b,c,d,e,f]

end Ternary.Thorn
