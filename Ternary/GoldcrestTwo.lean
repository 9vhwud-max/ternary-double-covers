import Ternary.GoldcrestOrder

/-! Arbitrary pairs of templates, with no prior order on the coordinates. -/
namespace Ternary.Goldcrest
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

theorem tally_move (r : Motion j) (L : List (Box j)) (x : Point j) :
    tally (L.map r.box) x = tally L (r.pt x) := by
  simp [tally,Function.comp_def,r.one]

theorem mixed_move (r : Motion j) (h : DawnMix.Mixed L M) :
    DawnMix.Mixed (L.map r.box) (M.map r.box) := by
  intro x
  rw [tally_move,tally_move]
  exact h _

theorem even_move (r : Motion j) (h : Even L) : Even (L.map r.box) := by
  intro w
  simpa [total,Function.comp_def,r.area] using h (r.wd w)

theorem tail_form (r : Motion j) {e : Sheet j} (h : ∀ b∈L, Matches e b) :
    ∀ a∈L.map r.box, Matches (r.tag e) a := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact r.fits e b (h b hb)

theorem flag_move (r : Motion j) (L : List (Box j)) :
    Greylag.live (L.map r.box)=Greylag.live L := by simp [Greylag.live]

theorem two_free {e f : Sheet j} (h : DawnMix.Mixed (L++D) M)
    (hl : Twice L) (hd : Twice D)
    (he : ∀ b∈L, Matches e b) (hf : ∀ b∈D, Matches f b) :
    2^j+Greylag.live L+Greylag.live D ≤ L.length+D.length+M.length := by
  obtain ⟨r,hr⟩ := arrange e f
  let A := [L.map r.box,D.map r.box]
  have hm : DawnMix.Mixed A.flatten (M.map r.box) := by
    simpa [A] using mixed_move r h
  have hs : Solid A := by
    intro C hc
    simp only [A,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl
    · exact even_move r (even hl)
    exact even_move r (even hd)
  have hg (C) (hc : C∈A) :
      (∀ b∈C, Matches (r.tag e) b) ∨ (∀ b∈C, Matches (r.tag f) b) := by
    simp only [A,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl
    · exact .inl (tail_form r he)
    exact .inr (tail_form r hf)
  have ht := two_templates hm hs (agree_early hr) hg
  simpa [A,groups,flag_move,Nat.add_assoc] using ht

end Ternary.Goldcrest
