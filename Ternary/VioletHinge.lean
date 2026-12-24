import Ternary.VioletPlace

/-! Two occupied positions of the first pair exclude the other frame entries. -/
namespace Ternary.Violet
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {L : List (Box 6)} {s t r b c i j k l : I} {u v : Letter}

theorem incoming_hub (h : Double L) (a : Ready L r) (rs : r≠s) (rt : r≠t)
    (x : Link L s u r .hub) (y : Link L t v r .hub) : s=t := by
  obtain ⟨w,n⟩ := a
  obtain ⟨a,b,c,i,j,F⟩ := frame_of_minimum h n
  have q := locate h F rs x
  have p := locate h F rt y
  simp at p q
  exact q.trans p.symm

theorem incoming_main (h : Double L) (a : Ready L r) (rs : r≠s) (rt : r≠t)
    (x : Link L s u r (.main k)) (y : Link L t v r (.main k)) : s=t := by
  obtain ⟨w,n⟩ := a
  obtain ⟨a,b,c,i,j,F⟩ := frame_of_minimum h n
  have q := locate h F rs x
  have p := locate h F rt y
  simp at p q
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,ij,_⟩ := F.sep
  rcases p with p|p <;> rcases q with q|q <;> grind -lia

theorem Frame.hinge (h : Double L) (x : Frame L s u t b c i j) (m : Ready L t) :
    ¬Ready L c ∧ ¬Ready L i ∧ ¬Ready L j := by
  obtain ⟨v,n⟩ := m
  obtain ⟨st,_,sc,si,sj,_,tc,ti,tj,_,bi,bj,ci,cj,ij,_⟩ := x.sep
  have a := reverse h n st.symm (x.side h)
  cases a with
  | @side _ _ k l y =>
    have z : Link L t v i (.main j) ∧ Link L t v j (.main i) := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,all⟩ := y.sep
      have r : i=k ∨ i=l := by
        rcases all i with E|E|E|E|E|E <;> grind -lia
      have d : j=k ∨ j=l := by
        rcases all j with E|E|E|E|E|E <;> grind -lia
      rcases r with rfl|rfl <;> rcases d with d|d
      · exact False.elim (ij d.symm)
      · subst l; exact ⟨y.main h,y.ij.main h⟩
      · subst k; exact ⟨y.ij.main h,y.main h⟩
      · exact False.elim (ij d.symm)
    exact ⟨fun w => st (incoming_hub h w sc.symm tc.symm (x.hub h) (y.hub h)),
      fun w => st (incoming_main h w si.symm ti.symm (x.main h) z.1),
      fun w => st (incoming_main h w sj.symm tj.symm (x.ij.main h) z.2)⟩

end Ternary.Violet
