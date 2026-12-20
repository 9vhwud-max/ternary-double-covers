import Ternary.PlaneCutCases
import Ternary.IslandBudget

/-!
# A forced crossing in every deficient five-component island
-/
namespace Ternary.Active.Refine.PlaneCut
open Lower Chart SupportCode Corner
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}

private theorem find_cluster (h : Double L) (w : Five L)
    (bin : ∀ c, K c ≤ 1) (cl : ClosedOn L K) (loss : subtotal K (count L) < census 1 1 K) :
    ∃ c i, K c = 1 ∧ cluster L c i := by
  classical
  have b := island_bridge h w cl
  apply Classical.byContradiction
  intro no
  have vanish (c) : K c * sumI (fun i => bridgeFlag L i c) = 0 := by
    by_cases hc : K c = 0
    · rw [hc,Nat.zero_mul]
    have one : K c = 1 := by have := bin c; omega
    have f (i) : bridgeFlag L i c = 0 := ite_eq_right (fun t => no ⟨c,i,one,t.2⟩)
    simp [f,sumI_zero]
  have z : bridgeIn L K = 0 := by
    unfold bridgeIn subtotal
    rw [funext vanish,census_const,Nat.zero_mul]
  omega

theorem intense_meet (h : Double L) (w : Five L)
    (bin : ∀ c, K c ≤ 1) (cl : ClosedOn L K) (loss : subtotal K (count L) < census 1 1 K) :
    ∃ c i j, K c = 1 ∧ i ≠ j ∧ intense L i c ∧ intense L j c := by
  classical
  obtain ⟨c,i,one,_,_,hi,_,R,H,_,cnt,_,_,_,_,lo⟩ :=
    find_cluster h w bin cl loss
  apply Classical.byContradiction
  intro no
  have point (u) : hot L (put c i u) ≤ 1 := by
    have k : K (put c i u) = 1 := (cl c i hi.1 u).trans one
    have e : intense L i (put c i u) := by
      by_cases p : intense L i (put c i u)
      · exact p
      have := (same L i c u).1
      simp [extra,p,hi] at this
    have comp (j) : extra L j (put c i u) ≤ (if j=i then 1 else 0) := by
      by_cases ij : j=i
      · subst j; simp [extra,e]
      have nj : ¬intense L j (put c i u) := fun y => no ⟨_,i,j,k,Ne.symm ij,e,y⟩
      simp [extra,nj]
    have s := sumI_mono comp
    rw [sumI_delta] at s
    exact s
  have := point none; have := point (some 0); have := point (some 1); have := point (some 2)
  simp only [allAt,sum4,sum3] at cnt
  omega

/-- The heavy alternative need not occur inside the island. In the
light alternative the entire twelve-window strip, not necessarily
the remaining four corners, must lie in the island. -/
theorem island_witness (h : Double L) (f : Five L)
    (bin : ∀ c, K c ≤ 1) (cl : ClosedOn L K) (loss : subtotal K (count L) < census 1 1 K) :
    ∃ (i j : Fin d) (g : Grid i j) (x a : Cut), K (g.cell x a) = 1 ∧
      intense L i (g.cell x a) ∧ intense L j (g.cell x a) ∧
      ((∃ u r, 4 ≤ N L g u r) ∨
       ∃ y z t b v w, Named L g x y z t a b v w ∧
        shapes (N L g y b) (N L g z b) (N L g t b) (N L g y v) (N L g y w)
          (N L g z v) (N L g t v) (N L g z w) (N L g t w) ∧
        (∀ u r, K (g.cell u a) = 1 ∧ K (g.cell u b) = 1 ∧
          K (g.cell x r) = 1 ∧ K (g.cell y r) = 1) ∧
        16 ≤ sum4 (fun u => N L g u a) + sum4 (fun u => N L g u b) +
          (N L g x v + N L g x w) + (N L g y v + N L g y w)) := by
  obtain ⟨c,i,j,k,ne,hi,hj⟩ := intense_meet h f bin cl loss
  let g := plane c ne
  let x := axis c i
  let a := axis c j
  have e : g.cell x a = c := by simp only [g,x,a,plane,put_back]
  have ki : K (g.cell x a) = 1 := by rw [e,k]
  have pi : intense L i (g.cell x a) := by rw [e]; exact hi
  have pj : intense L j (g.cell x a) := by rw [e]; exact hj
  refine ⟨i,j,g,x,a,ki,pi,pj,?_⟩
  by_cases heavy : ∃ u r, 4 ≤ N L g u r
  · exact .inl heavy
  have l : Light L g := by
    intro u r
    have upper : ¬4 ≤ N L g u r := fun a => heavy ⟨u,r,a⟩
    have even := (on_line h i (g.cell u r) u).2
    rw [g.row] at even
    unfold N at upper
    omega
  obtain ⟨y,z,t,b,v,w,p⟩ := named h l pi pj
  refine .inr ⟨y,z,t,b,v,w,p,classify h l p,p.toStrip.cover cl ki,?_⟩
  have := p.toStrip.mass
  have cap : N L g y b ≤ 2 := l y b
  omega

end Ternary.Active.Refine.PlaneCut
