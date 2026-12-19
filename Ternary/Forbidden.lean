import Ternary.Companion
import Ternary.SevenSpread
import Ternary.SmallChild

/-! The obstruction already appears at a single ordinary axis, without
any hypothesis on the parent's rank-three marginal. -/
namespace Ternary.Joint
open Lower Chart

theorem forbidden_triple {L : List (Box 9)} {s i : Fin 9} {v : Fin 3}
    (h : Double L) (ha : C L 0 = 0) (hb : C L 1 = 3) (hs : Xi L s = 3)
    (hi : Xi L i = 0) (hne : i ≠ s) (his : Xij L i s = 0)
    (ht : sumI (Xij L i) = 5)
    (hm : ∀ j, Xij L i j = 5 → sumI (Xij L j) = 5)
    (hv : C (restrictList L i v) 1 = 7)
    (hc : C (restrictList L i v) 2 = 7)
    (ho : ∀ w, w ≠ v → C (restrictList L i w) 2 = 15) : False := by
  obtain ⟨j,hjs,hji,hx,hy,hy'⟩ := model_pairs h ha hb hs hi hne his ht hv
  obtain ⟨j',hj'⟩ := keep i j (Ne.symm hji)
  obtain ⟨s',hs'⟩ := keep i s hne
  rw [keep_Y L i j (Ne.symm hji) v j' hj'] at hy
  rw [keep_Y L i s hne v s' hs'] at hy'
  have ne : j' ≠ s' := by intro e; subst j'; omega
  have he (w : Fin 3) : C (restrictList L i w) 0 = 0 := by have := one_cut L i w; omega
  have thin (w : Fin 3) (hw : w ≠ v) :
      ∃ a, ∀ k, k ≠ a → Xij (restrictList L i w) j' k = 0 := by
    have ⟨hr,hj⟩ := other_child h ha hb hs hi hne his ht hv hw hx
    rw [keep_Y L i j (Ne.symm hji) w j' hj'] at hj
    exact small_child (restrict_double h i w) (he w) hr (ho w hw) hj
  obtain ⟨p,q,hp,hq,hle⟩ := siblings v
  obtain ⟨a,ha'⟩ := thin p hp
  obtain ⟨b,hb'⟩ := thin q hq
  obtain ⟨k,hka,hkb,hk⟩ := seven_spread (restrict_double h i v) (he v) hv hc ne hy hy' a b
  have hn : j' ≠ k := by intro e; subst k; exact hk (by simp [Xij])
  have hfull : sumI (Xij L j) = Xij L j i := by rw [hm j hx,Xij_symm,hx]
  have hu := companion_cap hji hn hj' hfull hle
  rw [ha' k hka,hb' k hkb] at hu
  omega

end Ternary.Joint
