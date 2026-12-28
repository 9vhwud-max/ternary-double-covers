import Ternary.PomarineOffer

/-! Test propagation before payment and the full four-child estimate. -/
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

def fresh (F : List (Sheet d)) (u : Cut) : List (Sheet d) :=
  if u=none then F else []

/-- Propagation only uses coverage of lost tests, not the number of
fresh sheets. The bill itself can be settled later. -/
theorem relay {F : List (Sheet d)} (hs : Even B) (ht : Filled [B] P [])
    (hf : ∀ w, Triple B w → Omit F w) (u : Cut) :
    Filled [crop u B] (crop u P) (fresh F u) := by
  intro w
  rcases ht (u,w) with ⟨_,he,_⟩|⟨C,hc,ha⟩|hm
  · cases he
  · rw [List.mem_singleton.mp hc] at ha
    by_cases hg : u=none → carry B w % 2=0
    · unfold Active at ha
      rw [bit_crop u w hg,mark_crop] at ha
      exact .inr (.inl ⟨_,List.mem_cons_self,ha⟩)
    have hu : u=none := Classical.byContradiction (fun ne => hg (fun h => False.elim (ne h)))
    subst u
    by_cases ho : Active (crop none B) w
    · exact .inr (.inl ⟨_,List.mem_cons_self,ho⟩)
    exact .inl (hf w (all_colours hs (fun he => hg (fun _ => he)) ho))
  rw [mark_crop] at hm
  exact .inr (.inr hm)

theorem letters_free {F : List (Sheet d)} (hs : Even B) (ht : Filled [B] P [])
    (hf : Receipt B S F) (i : Fin 3) :
    Filled [crop (some i) B] (crop (some i) P) [] := relay hs ht hf.covers (some i)

theorem sum_prices {F : List (Sheet d)} {k : Nat}
    (hs : 2^d+Greylag.live (crop none B) ≤ (crop none B).length+(crop none P).length+F.length+x)
    (hl : ∀ i, 2^d+Greylag.live (crop (some i) B)+k ≤
      (crop (some i) B).length+(crop (some i) P).length) :
    2*2^(d+1)+lives B+3*k ≤ 2*(B.length+P.length)+F.length+x := by
  have hb := crop_len B
  have hp := crop_len P
  have := hl 0
  have := hl 1
  have := hl 2
  unfold lives
  simp only [Greylag.four] at hb hp ⊢
  rw [Nat.pow_succ]
  omega

theorem plain_price (hs : Even L) (hd : Uses L T) (ht : Filled [L] M [])
    (hh : T.length≤4) : 2^d+Greylag.live L≤L.length+M.length := by
  have h := unordered d (x:=0) hs hd ht hh (by simp [Enough])
  simpa [Price,groups,size] using h

end Ternary.Pomarine
