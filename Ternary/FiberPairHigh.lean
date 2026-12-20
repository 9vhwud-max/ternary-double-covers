import Ternary.FiberPairLarge

/-! Exclusion of twelve or more all-pair words on five axes. -/
namespace Ternary.FiberPair
open Lower Chart
variable {I : Ax} {L : Fam}

private theorem fourUpper (h : Valid I L) (hd : I.Nodup) (he : I.length = 5)
    (i) (hi : i ∈ I) (hl : ∀ u, 8 ≤ (cut L i u).length)
    (j) (hj : j ∈ I) (ne : i ≠ j) (v) : size L j v ≤ 4 := by
  have cap (u : Fin 3) : size (cut L i u) j v ≤ 3 := by
    have := (marginal h hd he hi u).bounds.1
    have := hl u
    have s := child h hd he hi hj ne u
    by_cases e : (cut L i u).length = 9
    · exact Nat.le_of_eq (s.1 e v)
    exact ((s.2.1 (by omega)).2.1 v).2
  have := cap 0; have := cap 1; have := cap 2
  have := twice L i j (u:=0) (v:=1) (w:=2) (by decide) (by decide) (by decide) v
  omega

private theorem below13 (h : Valid I L) (hd : I.Nodup) (he : I.length = 5) :
    L.length ≤ 12 := by
  apply Nat.le_of_not_lt
  intro bg
  have low (i) (hi : i ∈ I) (u) : L.length ≤ size L i u + 9 := by
    have := (marginal h hd he hi u).bounds.1
    have := len_cut L i u
    omega
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil I (by intro e; rw [e] at he; contradiction)
  obtain ⟨j,hj,ne⟩ := other hd he hi
  have enough (u) : 8 ≤ (cut L i u).length := by
    have := low i hi 0; have := low i hi 1; have := low i hi 2
    have := len_cut L i u
    have s := len3 L i
    simp only [sum3] at s
    rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;> omega
  have up := fourUpper h hd he i hi enough j hj ne
  have := up 0; have := up 1; have := up 2
  have s := len3 L j
  simp only [sum3] at s
  omega

private theorem max_four {n T t x y z : Nat} (h : Row Good4 16 n T t x y z)
    (hn : n = 12) (hm : T ≤ 5*t) : x = 4 ∧ y = 4 ∧ z = 4 := by
  obtain ⟨xy,yz,s,cap,a,b,c,ha,hb,hc,total⟩ := h
  have upper := ha.bounds.1
  by_cases e : x = 3
  · have ht : t ≤ 42 := by omega
    have ea : a = 72 := by unfold Good4 at ha; omega
    rcases (show y = 3 ∨ y = 4 by omega) with p|p
    · have eb : b = 72 := by unfold Good4 at hb; omega
      have ec : 32 ≤ c := by unfold Good4 at hc; omega
      omega
    · have eb : b = 56 := by unfold Good4 at hb; omega
      have ec : c = 44 := by unfold Good4 at hc; omega
      omega
  omega

theorem high {I : Ax} {L : Fam} (h : Valid I L) (hd : I.Nodup) (he : I.length = 5)
    (hm : 12 ≤ L.length) : False := by
  have hn := Nat.le_antisymm (below13 h hd he) hm
  obtain ⟨⟨k,hk,ek⟩,⟨i,hi,ei⟩⟩ := between (line I L) he (by decide)
  obtain ⟨u,v,w,uv,uw,vw,r⟩ := getRow class4 h hd he hi
  obtain ⟨eu,ev,ew⟩ := max_four r hn ei
  have base (a : Fin 3) : size L i a = 4 := by
    rcases (show a=u ∨ a=v ∨ a=w by omega) with rfl|rfl|rfl <;> assumption
  have enough (a) : 8 ≤ (cut L i a).length := by
    have := len_cut L i a; have := base a; omega
  have hall (j) (hj : j ∈ I) (a : Fin 3) : size L j a = 4 := by
    by_cases e : i=j
    · subst j; exact base a
    have up := fourUpper h hd he i hi enough j hj e
    have := up 0; have := up 1; have := up 2
    have s := len3 L j
    simp only [sum3] at s
    rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl|rfl|rfl <;> omega
  have len (j) (hj : j ∈ I) (a) : (cut L j a).length = 8 := by
    have := len_cut L j a; have := hall j hj a; omega
  have score (j) (hj : j ∈ I) : full I L = line I L j + 168 := by
    have val (a) : full (I.erase j) (cut L j a) = 56 := by
      have e := marginal h hd he hj a
      have := len j hj a
      unfold Good4 at e
      omega
    rw [full_slice L hd hj]
    simp only [sum3,val]

  have ht (j) (hj : j ∈ I) : line I L j = 42 := by
    change 5 * line I L k ≤ full I L at ek
    change full I L ≤ 5 * line I L i at ei
    have := score i hi; have := score k hk; have := score j hj
    omega
  apply no444 h hd he hn hall ht
  intro i' hi' j hj ij a b
  exact ((child h hd he hi' hj ij a).2.1 (len i' hi' a)).2.1 b

end Ternary.FiberPair
