import Ternary.FiberPairLarge

/-! Ruling out the eleven-word case by compatibility of two different axes. -/
namespace Ternary.FiberPair
open Lower Chart
set_option maxHeartbeats 500000
variable {I : Ax} {L : Fam} {i j : Nat}

theorem sibling (h : Valid I L) (hd : I.Nodup) (he : I.length = 5) (hm : L.length=11)
    (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j) (h344 : ∀ u, 3 ≤ size L i u ∧ size L i u ≤ 4) :
    (∀ z, 3 ≤ size L j z) ∧ line I L j ≠ 36 := by
  obtain ⟨a,b,c,p,q,s,r⟩ := getRow class4 h hd he hi
  obtain ⟨ha,hb,hc⟩ : (cut L i a).length = 8 ∧ (cut L i b).length = 7 ∧ (cut L i c).length = 7 := by
    have := r.sum; have := r.hxy; have := r.hyz
    have := h344 a; have := h344 b; have := h344 c
    have := len_cut L i a; have := len_cut L i b; have := len_cut L i c
    omega
  obtain ⟨t,h₁,z,e⟩ := (child h hd he hi hj hne a).2.1 ha
  have t₂ := (child h hd he hi hj hne b).2.2 hb
  have t₃ := (child h hd he hi hj hne c).2.2 hc
  have eq := line_slice L hd hi hj hne
  rw [sum_order p q s] at eq
  constructor
  · intro u
    have := h₁ u
    have := twice L i j p q s u
    have := twice L i j p q s z
    rcases t₂ with ⟨_,h₂⟩|⟨_,h₂⟩ <;> rcases t₃ with ⟨_,h₃⟩|⟨_,h₃⟩ <;>
      have := h₂ u <;> have := h₃ u <;> have := h₂ z <;> have := h₃ z <;> omega
  · omega

theorem drop144 (h : Valid I L) (hd : I.Nodup) (he : I.length = 5) (hm : L.length=11)
    (hh : ∀ i ∈ I, ∀ u, 3 ≤ size L i u) (hi : i ∈ I) :
    full I L = line I L i + 144 := by
  have hb (j) (hj : j ∈ I) (a : Fin 3) : size L j a ≤ 5 := by
    have := len3 L j
    have := hh j hj 0; have := hh j hj 1; have := hh j hj 2
    unfold sum3 at *
    rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl|rfl|rfl <;> omega
  have val (u) : full (I.erase i) (cut L i u) + 12*size L i u = 92 := by
    have hy := hh i hi u; have hz := hb i hi u; have eq := len_cut L i u
    have h6 (h6 : (cut L i u).length = 6) :
        full (I.erase i) (cut L i u) = 32 := by
      apply four6 (h.slice hd hi u) (hd.erase _) (by rw [List.length_erase_of_mem hi,he]) h6
      intro j hj a
      have := hb j (List.mem_of_mem_erase hj) a
      have := resid L i j u a
      omega
    have hg := marginal h hd he hi u
    unfold Good4 at hg; omega
  rw [full_slice L hd hi,sum3]
  have := val 0; have := val 1; have := val 2
  have hs := len3 L i
  unfold sum3 at hs
  omega

theorem exclude344 (h : Valid I L) (hd : I.Nodup) (he : I.length = 5) (hm : L.length=11)
    (hi : i ∈ I) (h344 : ∀ u, 3 ≤ size L i u ∧ size L i u ≤ 4) : False := by
  have hb (j) (hj : j ∈ I) : ∀ u, 3 ≤ size L j u := by
    by_cases e : i=j
    · subst j; exact fun u => (h344 u).1
    exact (sibling h hd he hm hi hj e h344).1
  obtain ⟨j,hj,ne⟩ := other hd he hi
  have nh := (sibling h hd he hm hi hj ne h344).2
  obtain ⟨⟨k,hk,ek⟩,⟨l,hl,el⟩⟩ := between (line I L) he (by decide)
  change 5 * line I L k ≤ full I L at ek
  change full I L ≤ 5 * line I L l at el
  have := drop144 h hd he hm hb hj
  have := drop144 h hd he hm hb hk
  have := drop144 h hd he hm hb hl
  omega

theorem eleven (h : Valid I L) (hd : I.Nodup) (he : I.length = 5) (hm : L.length=11) : False := by
  apply noEleven hd he hm
  · intro i hi u
    have := (marginal h hd he hi u).bounds.1
    have := len_cut L i u; omega
  · intro i hi j hj ne u v e
    have := len_cut L i u
    have := (child h hd he hi hj ne u).1 (by omega) v
    have := resid L i j u v; omega
  · exact fun _ hi => exclude344 h hd he hm hi
  · intro i hi j hj ne ha _ u v ea eb
    have aux (z : Fin 3) (hz : z ≠ u) : 2 ≤ size (part L i z) j v := by
      have hz₃ : size L i z = 3 := by
        have hs := len3 L i
        unfold sum3 at hs
        have := ha 0; have := ha 1; have := ha 2
        rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;>
          rcases (show z=0 ∨ z=1 ∨ z=2 by omega) with rfl|rfl|rfl <;> omega
      have := len_cut L i z
      have := ((child h hd he hi hj ne z).2.1 (by omega)).2.1 v
      have := resid L i j z v; omega
    have hsum := twice L i j (u:=0) (v:=1) (w:=2) (by decide) (by decide) (by decide) v
    have := resid L i j 0 v; have := resid L i j 1 v; have := resid L i j 2 v
    have := aux 0; have := aux 1; have := aux 2
    rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;> omega

end Ternary.FiberPair
