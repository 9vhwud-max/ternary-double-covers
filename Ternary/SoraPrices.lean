import Ternary.SoraRoutes

/-! Cold columns force hot rows at the other endpoint of a missing edge. -/
namespace Ternary.Sora
open Lower Chart Joint
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {f : Fin d → Fin d}
variable {o : Fin d → Z} {b : Box d}

theorem Block.cool_column (P : Block L s i j) (H : Hub L s o) (ik : i ≠ k)
    (jk : j ≠ k) (off : Xij L j k = 0) (h : price L o i j k = 0) :
    ∃ w, w ≠ o k ∧ ∀ v, row L i k j v w % 2 = 0 := by
  have cold : ¬ Hot L o i j k := fun t => by rw [price_hot t] at h; contradiction
  have same : ¬ Change L o i j k := by
    intro t
    unfold price at h; rw [ite_eq_right cold,ite_eq_left t] at h; contradiction
  obtain ⟨a,c,ha,hc,ac⟩ := other (o i)
  obtain ⟨x,y,hx,hy,xy⟩ := other (o k)
  have gap : ∃ w, w ≠ o k ∧ row L i k j a w % 2 = 0 := by
    by_cases e : row L i k j a x % 2 = 0
    · exact ⟨x,hx,e⟩
    by_cases f : row L i k j a y % 2 = 0
    · exact ⟨y,hy,f⟩
    have p := P.odds H ik jk off a ha
    rw [perm3 _ hx hy xy] at p
    apply False.elim
    apply cold
    refine ⟨a,ha,?_⟩
    intro w
    have all : w = o k ∨ w=x ∨ w=y := by
      have cover : ∀ a b c w : Z, b ≠ a → c ≠ a → b ≠ c → w=a ∨ w=b ∨ w=c := by
        decide +kernel
      exact cover _ _ _ _ hx hy xy
    rcases all with rfl|rfl|rfl <;> omega
  obtain ⟨w,hw,p⟩ := gap
  have r (v : Z) (hv : v ≠ o i) : row L i k j v w % 2 = 0 := by
    by_cases e : row L i k j v w % 2 = row L i k j a w % 2
    · exact e.trans p
    · exact (same ⟨v,a,w,hv,ha,e⟩).elim
  refine ⟨w,hw,?_⟩; intro v
  by_cases e : v=o i
  · subst v
    have u := P.column H ik jk off w
    rw [perm3 _ ha hc ac] at u
    have := r c hc; omega
  · exact r v e

theorem Block.force (P : Block L s i j) (Q : Block L s k l) (H : Hub L s o)
    (ik : i ≠ k) (jk : j ≠ k) (li : l ≠ i) (jl : j ≠ l) (z : Silent L i k)
    (h : price L o i j k = 0) : price L o k l i = 2 := by
  obtain ⟨w,hw,t⟩ := P.cool_column H ik jk (Q.other_zero j jl) h
  apply price_hot
  refine ⟨w,hw,?_⟩; intro v
  have := Q.relay P H ik.symm li jl.symm z.rev w v hw
  have := t v; omega

theorem Block.joint (P : Block L s i j) (Q : Block L s k l) (H : Hub L s o)
    (ik : i ≠ k) (jk : j ≠ k) (li : l ≠ i) (jl : j ≠ l) (z : Silent L i k) :
    2 ≤ price L o i j k + price L o k l i := by
  by_cases e : price L o i j k = 0
  · have := P.force Q H ik jk li jl z e; omega
  by_cases f : price L o k l i = 0
  · have := Q.force P H ik.symm li jk jl.symm z.rev f; omega
  omega

end Ternary.Sora
