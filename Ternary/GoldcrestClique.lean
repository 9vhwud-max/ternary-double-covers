import Ternary.GoldcrestForm

/-! The ordinary intersection graph can consist of any two isolated cliques. -/
namespace Ternary.Goldcrest
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

theorem joined (L D : List (Box j)) (x : Point j) :
    tally (L++D) x = tally L x + tally D x := by simp [tally]

theorem apart_sides (h : DawnMix.Mixed (L++D) M) (ha : Apart L D) :
    Twice L ∧ Twice D := by
  have both (x : Point j) :
      (tally L x=0 ∨ tally L x=2) ∧ (tally D x=0 ∨ tally D x=2) := by
    have he := h x
    rw [joined] at he
    by_cases hx : 0<tally L x ∧ 0<tally D x
    · obtain ⟨b,hb,eb⟩ := tally_witness hx.1
      obtain ⟨c,hc,ec⟩ := tally_witness hx.2
      exact False.elim (ha b hb c hc ⟨x,eb,ec⟩)
    omega
  exact ⟨fun x => (both x).1,fun x => (both x).2⟩

theorem two_cliques (h : DawnMix.Mixed (L++D) M)
    (hl : AllMeet L) (hd : AllMeet D) (ha : Apart L D) :
    2^j+Greylag.live L+Greylag.live D ≤ L.length+D.length+M.length := by
  obtain ⟨hm,hn⟩ := apart_sides h ha
  obtain ⟨e,he⟩ := clique_form hl hm
  obtain ⟨f,hf⟩ := clique_form hd hn
  exact two_free h hm hn he hf

theorem split_strict (h : DawnMix.Mixed (L++D) M)
    (hl : AllMeet L) (hd : AllMeet D) (ha : Apart L D)
    (hp : L≠[]) (hq : D≠[]) :
    2^j+2 ≤ (L++D).length+M.length := by
  have he := two_cliques h hl hd ha
  simp [Greylag.live,hp,hq] at he
  rw [List.length_append]
  omega

theorem clique_strict (h : DawnMix.Mixed L M) (hc : AllMeet L) (hp : L≠[]) :
    2^j < L.length+M.length := by
  have hm : DawnMix.Mixed (L++[]) M := by simpa using h
  have he := two_cliques hm hc (by simp [AllMeet]) (by simp [Apart])
  simp [Greylag.live,hp] at he
  omega

end Ternary.Goldcrest
