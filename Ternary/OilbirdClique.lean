import Ternary.OilbirdCover

/-! Three isolated ordinary cliques have separate credits. -/
namespace Ternary.Oilbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}


variable {C E : List (Box j)}

theorem three_cliques (h : DawnMix.Mixed (C++D++E) M)
    (c : AllMeet C) (t : AllMeet D) (u : AllMeet E)
    (a : Apart C D) (b : Apart C E) (z : Apart D E) :
    2^j+Greylag.live C+Greylag.live D+Greylag.live E ≤
      C.length+D.length+E.length+M.length := by
  have h' : DawnMix.Mixed (C++(D++E)) M := by rwa [List.append_assoc] at h
  have ac : Apart C (D++E) := fun x hx y hy =>
    (List.mem_append.mp hy).elim (a _ hx _) (b _ hx _)
  have ad : Apart D (C++E) := by
    intro x hx y hy p
    rcases List.mem_append.mp hy with l|r
    · exact a _ l _ hx (meet_swap p)
    exact z _ hx _ r p
  have ae : Apart (C++D) E := fun x hx y hy =>
    (List.mem_append.mp hx).elim (fun q => b _ q _ hy) (fun q => z _ q _ hy)
  have h'' : DawnMix.Mixed (D++(C++E)) M := by
    intro x
    have q := h x
    simp only [joined] at q ⊢
    omega
  have hc := (apart_sides h' ac).1
  have hd := (apart_sides h'' ad).1
  have he := (apart_sides h ae).2
  obtain ⟨k,uk⟩ := clique_form c hc
  obtain ⟨l,ul⟩ := clique_form t hd
  obtain ⟨m,um⟩ := clique_form u he
  have r : Solid [C,D,E] := by
    simp [Solid]
    exact ⟨even hc,even hd,even he⟩
  have v : DawnMix.Mixed [C,D,E].flatten M := by simpa using h'
  have w := three_templates (e:=k) (f:=l) (g:=m) v r (by
    intro X q
    simp only [List.mem_cons,List.not_mem_nil,or_false] at q
    rcases q with rfl|rfl|rfl
    · exact .inl uk
    · exact .inr (.inl ul)
    exact .inr (.inr um))
  simpa [groups,Nat.add_assoc] using w

end Ternary.Oilbird
