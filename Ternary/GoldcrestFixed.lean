import Ternary.GoldcrestMeet

/-! A singleton on a clique forces that letter on every occurrence. -/
namespace Ternary.Goldcrest
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

theorem strict_tally {x y : Point j} (h : ∀ b∈L, hit b y ≤ hit b x) :
    tally L y ≤ tally L x ∧
    (tally L x ≤ tally L y → ∀ b∈L, hit b y = hit b x) := by
  induction L with
  | nil => exact ⟨Nat.le_refl _,by simp⟩
  | cons b L ih =>
    have hb := h b List.mem_cons_self
    obtain ⟨hs,he⟩ := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    rw [tally_head,tally_head]
    refine ⟨by omega,?_⟩
    intro ht c hc
    rcases List.mem_cons.mp hc with e|e
    · subst c;omega
    exact he (by omega) c e

/-- On a clique, the presence of one singleton freezes that axis. -/
theorem fixed_side {a : Fin 3} {b : Box (j+1)} (h : AllMeet B)
    (ht : Twice B) (hb : b∈B) (he : b.1=.one a) :
    ∀ c∈B, c.1=.one a := by
  have ha := common_letter h hb he
  intro c hc
  have unique (v : Fin 3) (hv : c.1.hit v=1) : v=a := by
    obtain ⟨x,hx,hy⟩ := h b hb c hc
    have h1 : hit c (v,x.2)=1 := by simp [hit,hv,(hit_split hy).2]
    have h2 := tally_mem hc h1
    have h3 := ht (v,x.2)
    have h4 := ht (a,x.2)
    have hm (d) (hd : d∈B) : hit d (v,x.2) ≤ hit d (a,x.2) := by
      rcases side01 d.1 v with e|e <;> simp [hit,ha d hd,e]
    have e := (strict_tally hm).2 (by omega) b hb
    simpa [hit,he,Side.hit,(hit_split hx).2] using e
  have one : ∀ (s : Side) (t : Fin 3), (∀ v, s.hit v=1 → v=t) → s=.one t := by
    intro s; cases s <;> rename_i u <;> revert u <;> decide
  exact one c.1 a unique

end Ternary.Goldcrest
