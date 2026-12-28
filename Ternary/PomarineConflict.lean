import Ternary.PomarineRelay

/-! Two sheets force a two-unit gain at each of the three letters. -/
namespace Ternary.Pomarine
open Lower Chart
set_option maxHeartbeats 2690000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Coot Sungrebe Sparrowhawk Robinchat
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}
variable {x y : Nat} {e f : Sheet d}
variable {b c : Box d}
open scoped Classical

def Strong (d : Nat) :=
  ∀ {L M : List (Box d)} {T : List (Sheet d)},
    Even L → Uses L T → Filled [L] M [] → T.length≤4 → Many L →
      2^d+2≤L.length+M.length

theorem letter_gain (ih : Strong d) {F : List (Sheet d)} (hs : Even B)
    (hd : Uses B S) (ht : Filled [B] P []) (ho : Oppose S)
    (hk : S.length≤5) (hf : Receipt B S F) (hh : 2≤F.length) (i : Fin 3) :
    2^d+Greylag.live (crop (some i) B)+1 ≤
      (crop (some i) B).length+(crop (some i) P).length := by
  have hm := hf.different hh i
  have hs' := (no_full ho).2 i
  have h := ih (even_crop hs _) (survive hd (some i)) (letters_free hs ht hf i)
    (by omega) hm
  rw [one_pos hm]
  omega

theorem letter_base {F : List (Sheet d)} (hs : Even B)
    (hd : Uses B S) (ht : Filled [B] P []) (ho : Oppose S)
    (hk : S.length≤5) (hf : Receipt B S F) (i : Fin 3) :
    2^d+Greylag.live (crop (some i) B)+0 ≤
      (crop (some i) B).length+(crop (some i) P).length := by
  have hs' := (no_full ho).2 i
  exact plain_price (even_crop hs _) (survive hd (some i))
    (letters_free hs ht hf i) (by omega)

theorem four_conflict (ih : Strong d) (hs : Even B) (hd : Uses B S)
    (ht : Filled [B] P []) (ho : Oppose S) (hp : Occupied B) (hl : 3≤lives B)
    (hk : S.length≤4) : 2^(d+1)+2≤B.length+P.length := by
  obtain ⟨F,hf⟩ := offer hd hp
  have hb := hf.slots
  have hc := (no_full ho).1
  have hr : Filled [crop none B] (crop none P) F := relay hs ht hf.covers none
  have ht' : Enough (cutSheets none S).length F (F.length-1) :=
    ⟨fun _ => by omega,by omega,by omega⟩
  have hm := unordered d (even_crop hs none) (survive hd none) hr (by omega) ht'
  simp [Price,groups,size] at hm
  have hf' := hf.full
  by_cases h : 2≤F.length
  · have ha := sum_prices (F:=F) (x:=F.length-1) hm
      (letter_gain ih hs hd ht ho (by omega) hf h)
    have := hf' (by omega)
    omega
  have ha := sum_prices (F:=F) (x:=F.length-1) hm
    (letter_base hs hd ht ho (by omega) hf)
  by_cases hz : F.length=0
  · omega
  have := hf' (by omega)
  omega

end Ternary.Pomarine
