import Ternary.KestrelFrame

/-! Every pattern (2,2,2) is synchronized, including the A versus J choice. -/
namespace Ternary.Kestrel
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Violet Willow
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {L : List (Box 6)} {s t j a b c : I} {u v w : Letter} {o : I → Letter} {q : Bool}

theorem two_targets {i k : I} (t2 : many L t=2) (j2 : many L j=2) (ne : t≠j)
    (x : t=i ∨ t=k) (y : j=i ∨ j=k) : many L i=2 ∧ many L k=2 := by
  rcases x with h|h <;> rcases y with g|g
  · exact False.elim (ne (h.trans g.symm))
  · rw [← h,← g]; exact ⟨t2,j2⟩
  · rw [← h,← g]; exact ⟨j2,t2⟩
  · exact False.elim (ne (h.trans g.symm))

theorem choose_block (h : Double L) (st : s≠t) (sj : s≠j) (tj : t≠j)
    (s2 : many L s=2) (t2 : many L t=2) (j2 : many L j=2) :
    ∃ o q a b, Block L o q s a b := by
  obtain ⟨u,n⟩ := (count_axis L s).2.2 (by omega)
  obtain ⟨a,b,c,i,k,f⟩ := frame_of_minimum h n
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,all⟩ := f.sep
  have z (d : I) (dn : s≠d) (d2 : many L d=2) :
      Ready L d ∧ (d=a ∨ d=b ∨ d=c ∨ d=i ∨ d=k) :=
    ⟨(count_axis L d).2.2 (by omega),(all d).resolve_left (Ne.symm dn)⟩
  obtain ⟨tr,_⟩ := z t st t2
  obtain ⟨jr,_⟩ := z j sj j2
  by_cases y : Ready L a ∨ Ready L b
  · have off : ¬Ready L c ∧ ¬Ready L i ∧ ¬Ready L k :=
      y.elim (f.hinge h) (f.ab.hinge h)
    have left (d : I) (dn : s≠d) (d2 : many L d=2) : d=a ∨ d=b := by
      obtain ⟨r,h0⟩ := z d dn d2
      rcases h0 with e|e|e|e|e
      · exact .inl e
      · exact .inr e
      · exact False.elim (off.1 (e ▸ r))
      · exact False.elim (off.2.1 (e ▸ r))
      · exact False.elim (off.2.2 (e ▸ r))
    obtain ⟨a2,b2⟩ := two_targets t2 j2 tj (left t st t2) (left j sj j2)
    obtain ⟨o,g⟩ := build_block h (show Slot L false s a b u from ⟨c,i,k,f⟩) s2 a2 b2
    exact ⟨o,false,a,b,g⟩
  have right (d : I) (dn : s≠d) (d2 : many L d=2) : d=c ∨ d=i ∨ d=k := by
    obtain ⟨r,h0⟩ := z d dn d2
    rcases h0 with e|e|e
    · exact False.elim (y (.inl (e ▸ r)))
    · exact False.elim (y (.inr (e ▸ r)))
    · exact e
  have w : Ready L i ∨ Ready L k := by
    rcases right t st t2 with te|te|te
    · rcases right j sj j2 with je|je|je
      · exact False.elim (tj (te.trans je.symm))
      · exact .inl (je ▸ jr)
      · exact .inr (je ▸ jr)
    · exact .inl (te ▸ tr)
    · exact .inr (te ▸ tr)
  have off := w.elim (f.wing h) (f.ij.wing h)
  obtain ⟨i2,k2⟩ := two_targets t2 j2 tj
    ((right t st t2).resolve_left (fun e => off (e ▸ tr)))
    ((right j sj j2).resolve_left (fun e => off (e ▸ jr)))
  obtain ⟨o,g⟩ := build_block h (show Slot L true s i k u from ⟨a,b,c,f⟩) s2 i2 k2
  exact ⟨o,true,i,k,g⟩

theorem any_other (u : Letter) : ∃ v : Letter, v≠u := by
  by_cases h : 0=u
  · exact ⟨1, by rw [← h]; decide⟩
  exact ⟨0,h⟩

theorem Block.axes (h : Block L o q s t j) : ∃ a b c, Six s t j a b c := by
  obtain ⟨v,n⟩ := any_other (o s)
  cases q
  · obtain ⟨a,b,c,f⟩ := h.fst v n
    exact ⟨a,b,c,f.sep⟩
  obtain ⟨a,b,c,f⟩ := h.fst v n
  obtain ⟨sa,sb,sc,st,sj,ab,ac,at',aj,bc,bt,bj,ct,cj,tj,all⟩ := f.sep
  refine ⟨a,b,c,st,sj,sa,sb,sc,tj,at'.symm,bt.symm,ct.symm,
    aj.symm,bj.symm,cj.symm,ab,ac,bc,?_⟩
  intro i
  rcases all i with h|h|h|h|h|h <;> simp [h]

end Ternary.Kestrel
