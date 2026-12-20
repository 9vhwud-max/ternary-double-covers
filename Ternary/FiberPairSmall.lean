import Ternary.FiberPairStep

namespace Ternary.FiberPair
open Lower Chart
set_option maxHeartbeats 500000
variable {I : Ax} {L : Fam} {i j : Nat} {n T t x y z : Nat}

theorem Good4.bounds (e : Good4 n T) :
    n ≤ 9 ∧ T ≤ 8*n ∧ (2 ≤ n → n ≤ 8 → T + 8 ≤ 8*n) ∧
    (2 ≤ n → n ≤ 7 → T + 12 ≤ 8*n) ∧ (2 ≤ n → n ≤ 5 → T + 16 ≤ 8*n) := by
  unfold Good4 at e; rcases e with h|h|h|h|h|h|h|h <;> omega

theorem tenArith (r : Row Good4 16 n T t x y z) (hn : n ≤ 10) (ht : 5*t ≤ T) :
    T ≤ 16*n := by
  obtain ⟨_,_,_,hp,a,b,c,ha,hb,hc,_⟩ := r
  obtain ⟨_,_,a₁,a₂,a₃⟩ := ha.bounds
  obtain ⟨_,_,b₁,b₂,b₃⟩ := hb.bounds
  obtain ⟨_,_,c₁,c₂,c₃⟩ := hc.bounds
  rcases (show x=0 ∨ x=1 ∨ 2≤x by omega) with e|e|e
  · have : t=0 := by omega
    omega
  · have : t=16 := by omega
    by_cases l : x+y≤5
    · have := c₃ (by omega) l; omega
    have := c₁ (by omega) (by omega)
    have := b₁ (by omega) (by omega)
    omega
  · have := a₁ (by omega) (by omega)
    have := b₁ (by omega) (by omega)
    by_cases l : x+y≤5
    · have := c₃ (by omega) l; omega
    have := c₂ (by omega) (by omega)
    have := b₂ (by omega) (by omega)
    omega

theorem fiveTen (h : Valid I L) (hd : I.Nodup) (he : I.length = 5) (hn : L.length ≤ 10) :
    full I L ≤ 16*L.length := by
  obtain ⟨⟨i,hi,ei⟩,_⟩ := between (line I L) he (by decide)
  obtain ⟨_,_,_,_,_,_,r⟩ := getRow class4 h hd he hi
  exact tenArith r hn ei

theorem fourCol (r : Row Good3 8 n T t x y z) :
    (n=6 → T=36 → (t=0 ∧ z=6) ∨ t=12) ∧
    (n=7 → T=44 → (t=8 ∧ x=1 ∧ y=1 ∧ z=5) ∨ (t=12 ∧ x=2 ∧ y=2 ∧ z=3)) ∧
    (n=8 → T=56 → t≤14 ∧ (t=14 → x=2 ∧ y=3 ∧ z=3)) ∧
    (n=9 → T=72 → x=3 ∧ y=3 ∧ z=3) := by
  obtain ⟨_,_,_,hp,a,b,c,h₁,h₂,h₃,_⟩ := r
  unfold Good3 at h₁ h₂ h₃
  rcases hp with hh|hh|hh|hh|hh <;> refine ⟨?_,?_,?_,?_⟩ <;> omega

theorem all_axes_eq {k : Nat} (he : I.length = 4) (eq : full I L = 4*k)
    (ub : ∀ i ∈ I, line I L i ≤ k) (hi : i ∈ I) : line I L i = k := by
  have h := total_le (I.erase i) (line I L) (fun _ => k) (fun j hj =>
    ub j (List.mem_of_mem_erase hj))
  rw [total_const,List.length_erase_of_mem hi,he] at h
  rw [full,total_perm (bring hi),total_cons] at eq
  have := ub i hi
  omega

theorem four8 (h : Valid I L) (hd : I.Nodup) (he : I.length = 4) (hn : L.length=8)
    (hi : i ∈ I) :
    line I L i = 14 ∧ (∀ u, 2 ≤ size L i u ∧ size L i u ≤ 3) ∧ ∃ u, size L i u = 3 := by
  have hT := class4 h hd he
  have e : full I L = 56 := by unfold Good4 at hT; omega
  have ub (j) (hj : j ∈ I) : line I L j ≤ 14 := by
    obtain ⟨_,_,_,_,_,_,r⟩ := getRow class3 h hd he hj
    exact ((fourCol r).2.2.1 hn e).1
  have et := all_axes_eq he (k:=14) e ub hi
  obtain ⟨a,b,c,p,q,s,r⟩ := getRow class3 h hd he hi
  obtain ⟨ea,eb,ec⟩ := ((fourCol r).2.2.1 hn e).2 et
  refine ⟨et,?_,b,eb⟩
  intro u
  rcases (show u=a ∨ u=b ∨ u=c by omega) with rfl|rfl|rfl <;> omega

end Ternary.FiberPair
