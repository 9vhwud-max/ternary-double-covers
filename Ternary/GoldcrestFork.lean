import Ternary.GoldcrestStep

/-! Find two adjacent physical points supporting a disjoint pair and a common box. -/
namespace Ternary.Goldcrest
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

theorem path_exit {b c a : Box j} (p : Meet b c) (q : Meet c a)
    (hn : ¬Meet b a) : Exit b c ∨ Exit a c := by
  induction j with
  | zero => exact False.elim (hn ⟨(),rfl,rfl⟩)
  | succ j ih =>
    obtain ⟨x,hb,hc⟩ := p
    obtain ⟨y,hd,ha⟩ := q
    have bx := hit_split hb
    have cx := hit_split hc
    have cy := hit_split hd
    have ay := hit_split ha
    by_cases hs : ∃ v, b.1.hit v=1 ∧ a.1.hit v=1
    · obtain ⟨v,hv,hw⟩ := hs
      have ht : ¬Meet b.2 a.2 := by
        rintro ⟨t,hb',ha'⟩
        exact hn ⟨(v,t),by simp [hit,hv,hb'],by simp [hit,hw,ha']⟩
      have h := ih ⟨x.2,bx.2,cx.2⟩ ⟨y.2,cy.2,ay.2⟩ ht
      exact h.imp (escape_back bx.1 cx.1) (escape_back ay.1 cy.1)
    obtain ⟨h,h0|h1⟩ := split_sides _ _ _ _ bx.1 ay.1 hs
    · exact .inl (escape_front hb hc h0 cy.1 h.symm)
    exact .inr (escape_front ha hd h1 cx.1 h)

def LocalFork (L : List (Box j)) :=
  ∃ b∈L, ∃ c∈L, ∃ a∈L, ∃ x y, Step x y ∧ ¬Meet b a ∧
      hit b x=1 ∧ hit c x=1 ∧ hit c y=1 ∧ hit a y=1

theorem localize {b c : Box j} (ht : Twice L) (hb : b∈L)
    (hc : c∈L) (he : Exit b c) : LocalFork L := by
  obtain ⟨x,y,hs,hx,h0,hy,h1,hm⟩ := he
  have pos := tally_mem hc h1
  have hxy : tally L x ≤ tally L y := by have := ht x; have := ht y; omega
  have h : ∃ a∈L, ¬Meet b a ∧ hit a y=1 := by
    apply Classical.byContradiction
    intro hn
    have hd (a) (ha : a∈L) : hit a y ≤ hit a x := by
      rcases hit01 a y with e|e
      · omega
      have hh : Meet b a := Classical.byContradiction
        (fun no => hn ⟨a,ha,no,e⟩)
      rw [e,hm _ hh e]; exact Nat.le_refl _
    have hz := (strict_tally hd).2 hxy b hb
    omega
  obtain ⟨a,ha,hn,ht⟩ := h
  exact ⟨b,hb,c,hc,a,ha,x,y,hs,hn,hx,h0,h1,ht⟩

theorem fork_close (ht : Twice L) (h : Fork L) : LocalFork L := by
  obtain ⟨b,hb,c,hc,a,ha,p,q,hn⟩ := h
  rcases path_exit p q hn with he|he
  · exact localize ht hb hc he
  exact localize ht ha hc he

end Ternary.Goldcrest
