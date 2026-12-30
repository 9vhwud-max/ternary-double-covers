import Ternary.VioletcapAgree

/-! Controlling the side not visible in the original three-axis panel. -/
namespace Ternary.Specklewing
open Lower Chart
set_option maxHeartbeats 5750000
set_option maxRecDepth 5756

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v z : Window d}
open scoped Classical
open Whiteneck
open Violetcap

variable {a x m : Ink}

theorem return_pair (h : Clean L I z l) (hl : l∈I) (hr : ∀ r, r∉I → r≠i → axis v r=axis z r)
    (hi : axis z i=some a) (hv : b∈units L v) (p : isPair (axis b i)=1)
    (ne : omission (axis b i)≠a) : isPair (axis b l)=1 := by
  have hs : shares I z (child v i a) := by
    intro r rr
    by_cases e : r=i
    · subst r; rw [child_axis,hi]
    rw [child,axis_put_other _ _ _ _ (Ne.symm e),hr r rr e]
  exact clean_pair h hl hs (carry_letter hv p ne)

/-- If a boundary occurrence misses both central letters, it reaches
the off-centre puncture instead. -/
theorem foreign_pair (p : Pin L z i j k a)
    (h : Clean L [j,k,l] z l) (g : Clean L [i,k,l] z l)
    (hb : b∈units L (tile z i j k a x m)) : isPair (axis b l)=1 := by
  have hs := inside z i j k a x m
  have hi := clean_pair (p.firm.1 i (by simp)) (by simp) hs hb
  have hj := clean_pair (p.firm.1 j (by simp)) (by simp) hs hb
  obtain ⟨u,hu⟩ := p.hi
  obtain ⟨w,hw⟩ := p.hj
  by_cases ei : omission (axis b i)=u
  · by_cases ej : omission (axis b j)=w
    · have ne : axis z k≠some m := by
        intro e
        have f := p.edge x m
        rw [ite_eq_left e] at f
        exact vacuum f hb
      obtain ⟨s,t,ns,nt,zero⟩ := p.gap m ne
      have qs := carry_letter hb hi (x:=s) (by rw [ei]; simp [hu] at ns; exact ns)
      rw [tile_i] at qs
      have qt := carry_letter qs hj (x:=t) (by rw [ej]; simp [hw] at nt; exact nt)
      rw [tile_j p.ij] at qt
      exact False.elim (vacuum zero qt)
    exact return_pair g (by simp) (fun r hr e => hs r (by simp at hr ⊢; grind)) hw hb hj ej
  exact return_pair h (by simp) (fun r hr e => hs r (by simp at hr ⊢; grind)) hu hb hi ei

end Ternary.Specklewing
