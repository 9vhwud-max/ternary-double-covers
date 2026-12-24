import Ternary.VioletHinge

/-! At most three axes of any six-cube can admit a five-dimensional minimum. -/
namespace Ternary.Violet
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {L : List (Box 6)} {s a b c i j : I} {u : Letter}

theorem Frame.minimum (p : Frame L s u a b c i j) : Minimum L s u := by
  have e := p.cost (fun _ _ _ _ _ => 1)
  unfold Minimum
  have g := restrict_total L s u (fun _ => 1)
  rw [total_const,Nat.one_mul] at g
  exact g.trans e

theorem Frame.wing (h : Double L) (x : Frame L s u a b c i j) (m : Ready L i) :
    ¬Ready L c := by
  obtain ⟨v,n⟩ := m
  obtain ⟨_,_,sc,si,_,_,_,_,_,_,_,_,ci,cj,_,_⟩ := x.sep
  have w := reverse h n si.symm (x.main h)
  cases w with
  | @main k l d _ y =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,all⟩ := y.sep
    intro p
    have sr : Ready L s := ⟨u,x.minimum⟩
    rcases all c with e|e|e|e|e|e
    · exact ci e
    · subst k; exact (y.hinge h p).2.1 sr
    · subst l; exact (y.ab.hinge h p).2.1 sr
    · subst d; exact si (incoming_hub h p sc.symm ci (x.hub h) (y.hub h))
    · exact sc e.symm
    · exact cj e

/-- One frame contains all the axes that have a minimum section
in either the first pair or the second pair, or in its centre alone. -/
theorem Frame.trio (x : Frame L s u a b c i j) (h : Double L) :
    ∃ k l, (∀ t, Ready L t → t=s ∨ t=k ∨ t=l) ∧ s≠k ∧ s≠l ∧ k≠l := by
  obtain ⟨sa,sb,sc,si,sj,ab,ac,_,_,_,_,_,_,_,ij,all⟩ := x.sep
  by_cases A : Ready L a
  · obtain ⟨f,g,z⟩ := x.hinge h A
    refine ⟨a,b,?_,sa,sb,ab⟩
    intro t w
    rcases all t with rfl|rfl|rfl|rfl|rfl|rfl <;> grind -lia
  by_cases B : Ready L b
  · obtain ⟨f,g,z⟩ := x.ab.hinge h B
    refine ⟨a,b,?_,sa,sb,ab⟩
    intro t w
    rcases all t with rfl|rfl|rfl|rfl|rfl|rfl <;> grind -lia
  by_cases C : Ready L c
  · have m : ¬ Ready L i := fun t => x.wing h t C
    have p : ¬ Ready L j := fun t => x.ij.wing h t C
    refine ⟨a,c,?_,sa,sc,ac⟩
    intro t w
    rcases all t with rfl|rfl|rfl|rfl|rfl|rfl <;> grind -lia
  refine ⟨i,j,?_,si,sj,ij⟩
  intro t w
  rcases all t with rfl|rfl|rfl|rfl|rfl|rfl <;> grind -lia

theorem contains_three (h : Double L) (r : Ready L s) :
    ∃ k l, (∀ t, Ready L t → t=s ∨ t=k ∨ t=l) ∧ s≠k ∧ s≠l ∧ k≠l := by
  obtain ⟨u,m⟩ := r
  obtain ⟨_,_,_,_,_,x⟩ := frame_of_minimum h m
  exact x.trio h

end Ternary.Violet
