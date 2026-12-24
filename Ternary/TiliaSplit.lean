import Ternary.TiliaLeaf

/-! A disconnection forces a split of the actual word occurrences, not just of the graph. -/
namespace Ternary.Tilia
open Lower Chart FiberPair Junco
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

open scoped Classical
variable {I J K : Ax} {L M A B : Fam} {i j k l : Nat} {a b c : Z} {x y p q : W}

def Fixed (L : Fam) (I : Ax) (x : W) := ∀ w ∈ L, Agree I w x

structure Split (I : Ax) (L : Fam) (J K : Ax) (A B : Fam) (x y : W) : Prop where
  axes : I.Perm (J ++ K)
  words : L.Perm (A ++ B)
  first : 0 < J.length
  second : 0 < K.length
  hx : x ∈ A
  hy : y ∈ B
  left : Fixed A K x
  right : Fixed B J y

theorem Split.flip (e : Split I L J K A B x y) : Split I L K J B A y x :=
  ⟨e.axes.trans List.perm_append_comm,e.words.trans List.perm_append_comm,
    e.second,e.first,e.hy,e.hx,e.right,e.left⟩

theorem split_exists (cl : Closed I L) (live : Live I L) (nc : ¬Complete I L) :
    ∃ J K A B x y, Split I L J K A B x y := by
  obtain ⟨J,p,v⟩ := find_leaf cl nc
  obtain ⟨i,hi⟩ := v.block.ne
  obtain ⟨k,hk,ko,c,w⟩ := v.gate
  let f : Nat → Bool := fun l => decide (l ∈ J)
  let g : W → Bool := fun u => decide (¬Agree J u p)
  let U := I.filter f
  let V := I.filter fun l => !f l
  let P := L.filter g
  let Q := L.filter fun u => !g u
  have eu {l} : l ∈ U ↔ l ∈ I ∧ l ∈ J := by simp [U,f]
  have ev {l} : l ∈ V ↔ l ∈ I ∧ l ∉ J := by simp [V,f]
  have ep {u} : u ∈ P ↔ u ∈ L ∧ ¬Agree J u p := by simp [P,g]
  have eq {u} : u ∈ Q ↔ u ∈ L ∧ Agree J u p := by simp [Q,g]
  obtain ⟨a,ap,_⟩ := third (p i) (p i)
  obtain ⟨x,xl,xi⟩ := live i (v.block.sub hi) a
  have xp : ¬Agree J x p := fun e => ap (xi.symm.trans (e i hi))
  obtain ⟨b,bc,_⟩ := third c c
  obtain ⟨y,yl,yk⟩ := live k hk b
  have yp := w.pinned yl (by rw [yk];exact bc)
  refine ⟨U,V,P,Q,x,y,(List.filter_append_perm f I).symm,(List.filter_append_perm g L).symm,
    List.length_pos_of_mem (eu.mpr ⟨v.block.sub hi,hi⟩),
    List.length_pos_of_mem (ev.mpr ⟨hk,ko⟩),ep.mpr ⟨xl,xp⟩,eq.mpr ⟨yl,yp⟩,?_,?_⟩
  · intro z hz l hl
    obtain ⟨zl,zp⟩ := ep.mp hz
    obtain ⟨il,oj⟩ := ev.mp hl
    obtain ⟨q,t,r⟩ := v.block.anchor il oj
    have y := v.same cl live il oj r
    have force (u) (ul : u ∈ L) (up : ¬Agree J u p) : u l = t :=
      r.other ul fun zq => up fun b hb => (zq _ hb).trans (y _ hb).symm
    exact (force z zl zp).trans (force x xl xp).symm
  · intro z hz l hl
    have u := (eu.mp hl).2
    exact ((eq.mp hz).2 _ u).trans (yp _ u).symm

theorem Split.nodup (e : Split I L J K A B x y) (d : I.Nodup) :
    J.Nodup ∧ K.Nodup ∧ ∀ i ∈ J, i ∉ K := by
  have h := (e.axes.nodup_iff.mp d)
  obtain ⟨a,b,r⟩ := List.nodup_append.mp h
  exact ⟨a,b,fun i hi hk => r i hi i hk rfl⟩

end Ternary.Tilia
