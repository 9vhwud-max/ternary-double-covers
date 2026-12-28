import Ternary.HillmynaBonus

/-! Compression covers the three-sheet case; the single-sheet case uses the bonus alternative. -/
namespace Ternary.Hillmyna
open Lower Chart
set_option maxHeartbeats 2720000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Coot Sungrebe Sparrowhawk Robinchat Pomarine Turnicid Petronia
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}
variable {x y : Nat} {e f : Sheet d}
variable {b c : Box d}
open scoped Classical

theorem star_debit {F : List (Sheet d)} (hs : Even B) (hd : Uses B S)
    (ht : Filled [B] P []) (ho : Oppose S) (hl : 3≤lives B) (hk : S.length≤5)
    (htight : Tight B S) (hf : Receipt B S F) :
    2^d+Greylag.live (crop none B)+3 ≤
      (crop none B).length+(crop none P).length+(lives B+litTotal B) := by
  have hc := (no_full ho).1
  have hb := hf.slots
  have hr : Filled [crop none B] (crop none P) F := relay hs ht hf.covers none
  have hm := budget d (even_crop hs none) (survive hd none) hr (by omega) (by omega)
  simp [Price,groups,size] at hm
  by_cases hz : F.length=0
  · omega
  have ha := hf.full (by omega)
  by_cases h : 2≤F.length
  · have hx : litTotal B=3 := by simp [litTotal,bonus,hf.different h]
    by_cases h2 : F.length=2
    · omega
    obtain ⟨e,he⟩ := htight (by omega)
    have he' : Enough [e].length F 1 := ⟨fun _ => by omega,by omega,by omega⟩
    have hp := unordered d (even_crop hs none) he hr (by rw [List.length_singleton];omega) he'
    simp [Price,groups,size] at hp
    omega
  rcases lit_or_low B with h1|⟨T,he,hT⟩
  · omega
  have he' : Enough T.length F 0 := ⟨fun _ => by omega,by omega,by omega⟩
  have hp := unordered d (even_crop hs none) he hr (by omega) he'
  simp [Price,groups,size] at hp
  omega

theorem five_conflict (hs : Even B) (hd : Uses B S) (ht : Filled [B] P [])
    (ho : Oppose S) (hp : Occupied B) (hl : 3≤lives B)
    (hc : Tight B S) (hk : S.length≤5) : 2^(d+1)+2≤B.length+P.length := by
  obtain ⟨F,hf⟩ := offer hd hp
  have hh := star_debit hs hd ht ho hl hk hc hf
  have hu (i) := bonus_step (even_crop hs (some i)) (survive hd (some i))
    (letters_free hs ht hf i) (by have := (no_full ho).2 i;omega)
  have := hu 0
  have := hu 1
  have := hu 2
  have hb := crop_len B
  have hm := crop_len P
  simp only [lives,litTotal,Greylag.four] at hh hl hm hb
  rw [Nat.pow_succ]
  omega

end Ternary.Hillmyna
