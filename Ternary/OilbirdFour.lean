import Ternary.OilbirdPeel

/-! The adjacent switch or four disjoint occurrences in any deficient cover. -/
namespace Ternary.Oilbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}


theorem recover_apart {C R : List (Box j)} (p : Apart C R)
    (q : ∀ x, tally D x=tally R x) : Apart C D := by
  rintro b u d v ⟨x,h,h'⟩
  have t := tally_mem v h'
  rw [q] at t
  obtain ⟨e,r,t⟩ := tally_witness t
  exact p _ u _ r ⟨x,h,t⟩

theorem strict (h : DawnMix.Mixed L M) (n : L≠[])
    (w : ¬FourApart L) (k : ¬Fork L) : 2^j<L.length+M.length := by
  obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil L n
  obtain ⟨C,R,c,a,f,s,m,l,t⟩ := peel k w b hb
  have h' : DawnMix.Mixed (C++R) M := by intro x;rw [t];exact h _
  by_cases z : R=[]
  · subst R
    simp only [List.append_nil] at h'
    have := clique_strict h' c m
    rw [List.length_nil] at l
    omega
  obtain ⟨r,v⟩ := List.exists_mem_of_ne_nil R z
  obtain ⟨D,E,d,e,p,_,u,q⟩ := Goldcrest.partition f s r v
  have a' := recover_apart a q
  have h'' : DawnMix.Mixed (C++D++E) M := by
    intro x
    rw [List.append_assoc,joined,q,←joined]
    exact h' _
  have y := three_cliques h'' c d e
    (fun b v x y => a' _ v _ (List.mem_append_left E y))
    (fun b v x y => a' _ v _ (List.mem_append_right D y)) p
  have g : Greylag.live C=1 := by simp [Greylag.live,m]
  omega

theorem four_or_fork (h : DawnMix.Mixed L M) (n : L≠[]) (z : L.length+M.length≤2^j) :
    FourApart L ∨ LocalFork L := by
  by_cases w : FourApart L
  · exact .inl w
  right
  exact fork_close (mixed_even h) (Classical.byContradiction
    (fun k => Nat.not_lt_of_ge z (strict h n w k)))

theorem strict_double (h : Double L) (hs : ¬FourApart L) (hf : ¬LocalFork L) :
    2^j < L.length := by
  have hm : DawnMix.Mixed L [] := by intro x;rw [h x];rfl
  have hp : L≠[] := by
    rintro rfl
    have ex : ∃ x : Point j, True := by
      clear h hm hs hf
      induction j with
      | zero => exact ⟨(),trivial⟩
      | succ j ih => obtain ⟨x,_⟩ := ih;exact ⟨(0,x),trivial⟩
    obtain ⟨x,_⟩ := ex
    have := h x
    contradiction
  apply Nat.lt_of_not_ge;intro z
  exact (four_or_fork hm hp z).elim hs hf

end Ternary.Oilbird
