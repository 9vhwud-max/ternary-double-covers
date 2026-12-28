import Ternary.OilbirdSwitch

/-! Use different continuation bounds on different children. -/
namespace Ternary.Oilbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}


theorem step {X : Palette (j+1)} {Y : Cut → Palette j} (f : Follows X Y)
    (hn : Narrow (X true)) (ih : ∀ u, Bound (Y u)) : Bound X := by
  intro V P R he hc hr ht
  obtain ⟨F,hf,hz⟩ := pay_new he (fun _ h => spend f hc h)
  have c : Compact R := fun a ha b hb => hn a (hr a ha) b (hr b hb)
  obtain ⟨Q,hq,hc'⟩ := compress R c
  have hs (u : Cut) (e) (h : e∈child Q F u) : Y u true e := by
    rcases List.mem_append.mp h with h|h
    · obtain ⟨a,ha,hx,rfl⟩ := cut_mem.mp h
      have g : ¬(u=none ∧ a.1=none) := by
        rintro ⟨rfl,w⟩;simp [w,admits] at hx
      simpa [flipAt,g] using f _ _ (hr a ((hq a).mp ha)) u
    cases u with
    | none => exact hz e h
    | some v => simp at h
  have hw := four_mono (f:=fun u => 2^j+groups (descend u V))
    (g:=fun u => Greylag.size (descend u V) (crop u P)+(child Q F u).length)
    (fun u => ih u (solid_children he u) (cool f hc u) (hs u) (propagate ht hq hf u))
  have z : Greylag.four (fun _ => 2^j) = 4*2^j := by simp only [Greylag.four];omega
  rw [four_add,four_add,step_cost,z,child_sum] at hw
  have := hf.2
  rw [Nat.pow_succ]
  omega

end Ternary.Oilbird
