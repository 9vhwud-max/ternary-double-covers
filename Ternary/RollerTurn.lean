import Ternary.RollerTags

/-! The four children share one rounding unit, including the hot-label cost. -/
namespace Ternary.Roller
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Oilbird
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

variable {C W : List (Sheet j)} {E R : List (Sheet (j+1))} {k : Nat}

theorem turn {p : Cut → Nat}
    (ih : ∀ u, Limit (cutSheets u E) (incoming u E R) (p u))
    (h : Greylag.four p+openCount R≤2*k+1) : Limit E R k := by
  intro V P Q he ht hq hf
  obtain ⟨F,hi,hz⟩ := pay_new he (fun _ hb => permission ht hb)
  obtain ⟨D,hd,hc⟩ := trim_bound hq
  have hs (u : Cut) : child D F u ⊆ incoming u E R := by
    intro e hm
    rcases List.mem_append.mp hm with m|m
    · obtain ⟨a,ha,hx,rfl⟩ := cut_mem.mp m
      exact List.mem_append_left _ (cut_mem.mpr ⟨_,hq ((hd a).mp ha),hx,rfl⟩)
    cases u with
    | some x => simp at m
    | none =>
      simp only [ite_true] at m
      exact List.mem_append_right _ (by simp [hz _ m])
  have hw := four_mono (f:=fun u => 2^j+groups (descend u V))
    (g:=fun u => Greylag.size (descend u V) (crop u P)+(child D F u).length+p u)
    (fun u => ih u (solid_children he u) (next_tags ht u) (hs u) (propagate hf hd hi u))
  have z : Greylag.four (fun _ => 2^j) = 4*2^j := by simp only [Greylag.four];omega
  rw [four_add,four_add,four_add,step_cost,z,child_sum] at hw
  have := hi.2
  rw [Nat.pow_succ]
  omega

def Letters (E R : List (Sheet (j+1))) (t : Nat) :=
  ∃ l : Fin 3 → Nat, l 0+l 1+l 2 ≤ t ∧
    ∀ v, Limit (cutSheets (some v) E) (cutSheets (some v) R) (l v)

theorem star_turn {t s : Nat}
    (hl : Letters E R t) (hs : Limit (cutSheets none E) (incoming none E R) s)
    (h : t+s+openCount R≤2*k+1) : Limit E R k := by
  obtain ⟨l,hg,hr⟩ := hl
  apply turn (p:=fun u => match u with | none => s | some v => l v)
  · rintro (_|v)
    · exact hs
    simpa [incoming,Flycatcher.child] using hr v
  change l 0+l 1+l 2+s+openCount R≤2*k+1
  omega

end Ternary.Roller
