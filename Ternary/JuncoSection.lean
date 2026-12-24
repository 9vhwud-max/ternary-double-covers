import Ternary.JuncoMax

/-! Maximal retained stars and the reduction to universal pivots. -/
namespace Ternary.Junco
open Lower Chart FiberPair
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J : Ax} {L M : Fam} {i j k l : Nat} {a b c : Z} {x y : W}

theorem Fork.lone {p q : Z} (f : Fork L i j k a p q) (h : Valid I L)
    (d : I.Nodup) (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I)
    (ji : j ≠ i) (kj : k ≠ j) (ki : k ≠ i)
    (cl : Closed (I.erase j) (cut L j a))
    (hl : l ∈ I) (li : l ≠ i) (lj : l ≠ j) (lk : l ≠ k) :
    ¬Edge (cut L j a) i l := by
  intro e
  have g : ¬Edge (cut L j a) l k := fun u =>
    f.base.notEdge (cl (erase_in lj hl) (erase_in ji.symm hi) (erase_in kj hk)
      li lk ki.symm e.symm u)
  obtain ⟨b,c,w⟩ := crossed g
  have eq := e.center f.base w
  obtain ⟨x,hx,xi,xl⟩ := e.varies (h.slice d hj a) (d.erase _) (erase_in ji.symm hi)
    (erase_in lj hl) li.symm p b
  exact f.off (mem_cut.mp hx).1 xi ((w.only hx xl).trans eq.symm)

theorem section_star (h : Valid I L) (d : I.Nodup) (hi : i ∈ I)
    (n : 4 ≤ I.length) (st : Star I L i)
    (cl : ∀ j ∈ I, ∀ a, Closed (I.erase j) (cut L j a)) :
    ∃ j ∈ I, j ≠ i ∧ ∃ a, Star (I.erase j) (cut L j a) i := by
  obtain ⟨j,a,S,f,m⟩ := largest d (by omega) L i
  have hj := f.1
  have ji := f.2.1
  refine ⟨j,hj,ji,a,?_⟩
  intro k hk ki
  have kj := erase_ne d hk
  have hk' := List.mem_of_mem_erase hk
  apply Classical.byContradiction;intro z
  obtain ⟨p,q,g⟩ := toGap h d hi f m hk' ki kj z
  obtain ⟨r⟩ := fork (st j hj ji) h d hi hj ji.symm g
  obtain ⟨l,hl,no⟩ := beyond d [i,j,k] (by simp;omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at no
  obtain ⟨li,lj,lk⟩ := no
  have y := r.lone h d hi hj hk' ji kj ki (cl j hj a) hl li lj lk
  obtain ⟨_,_,v⟩ := toGap h d hi f m hl li lj y
  obtain ⟨s⟩ := fork (st j hj ji) h d hi hj ji.symm v
  exact unrepeatable (st j hj ji) (st l hl li) h d hi hj hk' hl ji.symm (Ne.symm lk)
    r.rainbow s.rainbow

theorem extend_closed (h : Valid I L) (d : I.Nodup)
    (cl : ∀ j ∈ I, ∀ a, Closed (I.erase j) (cut L j a))
    (main : ∀ i ∈ I, 2 ≤ I.length → Star I L i → Complete I L) :
    Closed I L := by
  intro i j k hi hj hk ij ik jk x y
  by_cases p : Star I L i
  · have len : 2 ≤ I.length :=
      List.Nodup.length_le_of_subset (l₁:=[i,j]) (by simp [ij])
        (by intro u hu;simp at hu;rcases hu with rfl|rfl <;> assumption)
    exact main i hi len p j hj k hk jk.symm
  unfold Star at p
  obtain ⟨l,bad⟩ := Classical.not_forall.mp p
  have hl : l ∈ I := Classical.byContradiction fun w => bad (fun z => (w z).elim)
  have li : l ≠ i := fun w => bad (fun _ v => (v w).elim)
  have no : ¬Edge L i l := fun z => bad (fun _ _ => z)
  have jl : j ≠ l := by intro eq;subst l;contradiction
  have kl : k ≠ l := by intro eq;subst l;contradiction
  obtain ⟨a,b,g⟩ := crossed no
  obtain ⟨t,ne,_⟩ := third b b
  exact (cl l hl t (erase_in li.symm hi) (erase_in jl hj) (erase_in kl hk) ij ik jk
    (x.save h d hi hj ij g ne) (y.save h d hi hk ik g ne)).lift

end Ternary.Junco
