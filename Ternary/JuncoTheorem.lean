import Ternary.JuncoRow

/-! Dimension-free closure of the interaction graph and classification of universal-pivot profiles. -/
namespace Ternary.Junco
open Lower Chart FiberPair
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J : Ax} {L M : Fam} {i j k l : Nat} {a b c : Z} {x y : W}
variable {z : W}

theorem Frame.normal (r : Frame I L j a z) : Normal I L := by
  have p := r.two
  have v := len_cut L j a
  have t := r.norm.2.1
  have f := List.length_erase_of_mem r.hj
  have n := r.n
  refine ⟨by omega,by omega,?_⟩
  intro k hk
  by_cases kj : k = j
  · subst k
    obtain ⟨b,c,ab,ac,bc,x,y⟩ := r.balanced
    refine ⟨a,p,?_⟩
    intro u ua
    rcases (exhaust ab ac bc u).resolve_left ua with rfl|rfl <;> omega
  have mem := erase_in kj hk
  obtain ⟨s,hj⟩ := r.normal_cut mem
  have drop := len_cut L k (z k)
  have m := s.2.1;rw [List.length_erase_of_mem hk] at m
  refine ⟨z k,by omega,?_⟩
  intro u uz
  have pair := r.star.pair r.h r.d r.hj p
  obtain ⟨b,_,g⟩ := pair.retain hk kj
  have e : b = z k := by
    apply Classical.byContradiction;intro ne
    have := g _ (Ne.symm ne);omega
  subst b
  have := g u uz
  have := r.norm.unique r.n mem (r.cen k mem) uz
  have := size_drop L j k a u
  have := loss_balance L j k a u
  omega

theorem advance (h : Valid I L) (d : I.Nodup) (g : Children I L)
    (gc : ∀ k ∈ I, ∀ v, Children (I.erase k) (cut L k v))
    (hi : i ∈ I) (n : 4 ≤ I.length) (st : Star I L i) : Shape I L := by
  obtain ⟨j,hj,ji,a,s⟩ := section_star h d hi n st g.closed
  have u := erase_in ji.symm hi
  have nj := List.length_erase_of_mem hj
  have norm := (g j hj a).2 i u (by omega) s
  have wide := (st j hj ji).symm.wide h d hj hi ji
  have p := wide a
  have m := len_cut L j a
  by_cases four : I.length = 4
  · apply shape_four h d four
    rcases norm with x|x <;> have := x.2.1 <;> omega
  rcases norm with w|bad
  · obtain ⟨z,q⟩ := w.centres
    exact .inl (Frame.normal (z:=z) (j:=j) (a:=a)
      ⟨h,d,hj,by omega,g,gc,w,q,wide⟩)
  · have := bad.1;have := bad.2.1;have := atMostTen h d (by omega);omega

theorem main_of_smaller (h : Valid I L) (d : I.Nodup) (g : Children I L)
    (gc : ∀ k ∈ I, ∀ v, Children (I.erase k) (cut L k v)) : Main I L := by
  intro i hi n st
  by_cases big : 4 ≤ I.length
  · exact advance h d g gc hi big st
  obtain ⟨j,hj,ne⟩ := beyond d [i] (by simp;omega)
  have ji : j ≠ i := by simpa using ne
  have wide := (st j hj ji).wide h d hi hj ji.symm
  have m : 6 ≤ L.length := by
    have := len3 L i;unfold sum3 at this
    have := wide 0;have := wide 1;have := wide 2
    omega
  by_cases two : I.length = 2
  · have := class2 h d two;unfold Good2 at this;omega
  have three : I.length = 3 := by omega
  have := cap_three h d three
  exact .inl (shape_three h d three (by omega))

theorem classify (h : Valid I L) (d : I.Nodup) : Good I L := by
  suffices aux : ∀ n, ∀ {J : Ax} {M : Fam}, Valid J M → J.Nodup → J.length = n → Good J M
    from aux _ h d rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro J M v nd len
    have g : Children J M := by
      intro k hk a
      have sz := List.length_erase_of_mem hk
      have := List.length_pos_of_mem hk
      exact ih _ (by rw [sz];omega) (v.slice nd hk a) (nd.erase _) rfl
    refine finish v nd g (main_of_smaller v nd g ?_)
    intro k hk a l hl b
    have sz := List.length_erase_of_mem hk
    have sz' := List.length_erase_of_mem hl
    have := List.length_pos_of_mem hk
    have step := (v.slice nd hk a).slice (nd.erase _) hl b
    exact ih _ (by rw [sz',sz];omega) step ((nd.erase _).erase _) rfl

theorem transitive (h : Valid I L) (d : I.Nodup) : Closed I L := (classify h d).1

theorem universal (h : Valid I L) (d : I.Nodup) (hi : i ∈ I)
    (n : 2 ≤ I.length) (s : Star I L i) :
    Complete I L ∧ (Normal I L ∨ Nine I L) := by
  have q := (classify h d).2 i hi n s
  exact ⟨q.complete,q⟩

end Ternary.Junco
