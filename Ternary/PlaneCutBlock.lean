import Ternary.PlaneCut

/-!
# Classification of the four remaining entries of a triangle frame

The unobserved outside block is a constant matrix plus a rank-one
matrix determined by the contact pattern and one binary variable.
-/
namespace Ternary.Active.Refine.PlaneCut
open Lower Chart SupportCode Corner
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {g : Grid i j}
  {x y z t a b v w : Cut}

/-- A rectangle through one crossing extends diagonally to the
corresponding outside corner exactly when the alternative at that
crossing is the full rectangle. -/
theorem diagonal (p : Frame L g x y z t a b v w) :
    F L g x a z v = F L g x a y b * (N L g z a / 2) * (N L g x v / 2) := by
  by_cases row : N L g z a = 0
  · have e (B : Box d) (m : B ∈ L) : pair g x a z v B = 0 := by
      have hh := zero m row
      have no : ¬(H g x a B = 1 ∧ H g z v B = 1) :=
        fun h => by have := agree h.1 h.2 a; omega
      exact ite_eq_right no
    have h := total_eq e
    rw [total_const] at h
    simp [F,h,row]
  by_cases col : N L g x v = 0
  · have e (B : Box d) (m : B ∈ L) : pair g x a z v B = 0 := by
      have hh := zero m col
      have no : ¬(H g x a B = 1 ∧ H g z v B = 1) :=
        fun h => by have := agree h.1 h.2 v; omega
      exact ite_eq_right no
    have h := total_eq e
    rw [total_const] at h
    simp [F,h,col]
  obtain ⟨ra,ta⟩ := p.ha.resolve_left (fun h => row h.1)
  obtain ⟨xv,xw⟩ := p.vx.resolve_left (fun h => col h.1)
  have one (B : Box d) (m : B ∈ L) : pair g x a z v B + pair g x a y a B +
      pair g x a x b B = H g x a B + pair g x a y b B := by
    by_cases hit : H g x a B = 1
    · have hxy : (H g x a B = 1 ∧ H g y b B = 1) ↔
          H g y a B = 1 ∧ H g x b B = 1 := by
        constructor
        · rintro ⟨e,f⟩
          exact ⟨(agree e f _).symm.trans e,(agree e f _).trans f⟩
        · rintro ⟨e,f⟩
          exact ⟨hit,(agree e f _).trans f⟩
      have hxz : (H g x a B = 1 ∧ H g z v B = 1) ↔
          H g z a B = 1 ∧ H g x v B = 1 := by
        constructor
        · rintro ⟨e,f⟩
          exact ⟨(agree e f _).symm.trans e,(agree e f _).trans f⟩
        · rintro ⟨e,f⟩
          exact ⟨hit,(agree e f _).trans f⟩
      have := span g p.hor a B
      have := upright g p.ver x B
      have := zero m ta
      have := zero m xw
      simp only [pair,hxy,hxz]
      split <;> split <;> split <;> split <;> omega
    have := bit g x a B
    simp [pair,hit]
    omega
  have he := total_eq one
  rw [total_plus,total_plus,total_plus] at he
  change F L g x a z v + F L g x a y a + F L g x a x b = N L g x a + F L g x a y b at he
  have colBridge : F L g x a x b = 1 := bridge p.swap
  rw [bridge p,colBridge,p.xa] at he
  rw [ra,xv]; omega

private theorem sum_pair {B : Box d} (hz : H g z v B = 1) (x a : Cut) :
    pair g z v x a B = H g x a B := by
  have := bit g x a B
  simp only [pair,hz,true_and]
  split <;> omega

private theorem off_axis {B : Box d} (m : B ∈ L) (hz : H g z v B = 1)
    (s : Split (N L g x v) (N L g x w)) (r : Order a b v w) :
    H g x v B = H g x a B + H g x b B := by
  have := bit g x v B
  by_cases h : H g x v B = 1
  · have nw : H g x w B = 0 :=
      zero m (s.resolve_left (fun e => by have := zero m e.1; omega)).2
    have := upright g r x B
    omega
  have no (u : Cut) : H g x u B = 0 := by
    have ne : H g x u B ≠ 1 := fun e => h ((agree e hz _).trans hz)
    have := bit g x u B
    omega
  rw [no,no,no]

private theorem outside_split {B : Box d} (m : B ∈ L) (p : Frame L g x y z t a b v w) :
    H g z v B = pair g z v x a B + pair g z v x b B + pair g z v y a B +
      pair g z v y b B + pair g z v t w B := by
  by_cases hz : H g z v B = 1
  · have ht : H g t v B = H g t w B := by
      by_cases h : H g t v B = 1
      · have clear (u) (s : Split (N L g z u) (N L g t u)) : H g t u B = 0 := by
          rcases s with e|e
          · exact (agree h hz u).trans (zero m e.1)
          exact zero m e.2
        have := clear a p.ha
        have := clear b p.hb
        have := upright g p.ver t B
        omega
      have ne : H g t w B ≠ 1 := fun e => h ((agree e hz _).trans hz)
      have := bit g t w B; have := bit g t v B
      omega
    have := off_axis m hz p.vx p.ver
    have := off_axis m hz p.vy p.ver
    have := span g p.hor v B
    simp only [sum_pair hz]
    omega
  have := bit g z v B
  have eq : H g z v B = 0 := by omega
  simp [eq,pair]

/-- Exact outer-corner identity. The same baseline term and the same
binary full-rectangle count occur at every outside corner. -/
theorem cut (p : Frame L g x y z t a b v w) :
    N L g z v = F L g z v t w + F L g x a y b *
      (N L g z a / 2 + N L g z b / 2) * (N L g x v / 2 + N L g y v / 2) := by
  have e := total_eq (fun B m => outside_split m p)
  rw [total_plus,total_plus,total_plus,total_plus] at e
  change N L g z v = F L g z v x a + F L g z v x b + F L g z v y a +
      F L g z v y b + F L g z v t w at e
  rw [F.reverse _ _ z v x a,F.reverse _ _ z v x b,F.reverse _ _ z v y a,F.reverse _ _ z v y b,
    diagonal p,diagonal p.ab,diagonal p.xy,diagonal p.xy.ab,
    F.reverse _ _ y b x a,F.swap _ _ x a y b,F.cross _ _ x b y a] at e
  rw [e]
  simp only [Nat.mul_add,Nat.add_mul]
  omega

/-- All four values are determined, up to the common baseline and
the binary full-square count. -/
theorem block (p : Frame L g x y z t a b v w) :
    let m := F L g z v t w
    let f := F L g x a y b
    let k := N L g z a / 2 + N L g z b / 2
    let l := N L g x v / 2 + N L g y v / 2
    f ≤ 1 ∧ k ≤ 2 ∧ l ≤ 2 ∧ (k = 1 ∨ l = 1 → f = 1) ∧
    N L g z v = m + f * k * l ∧ N L g z w = m + f * k * (2-l) ∧
    N L g t v = m + f * (2-k) * l ∧ N L g t w = m + f * (2-k) * (2-l) := by
  have ha := p.ha; have hb := p.hb; have vx := p.vx; have vy := p.vy
  unfold Split at ha hb vx vy
  have k : N L g t a / 2 + N L g t b / 2 =
      2-(N L g z a / 2 + N L g z b / 2) := by omega
  have l : N L g x w / 2 + N L g y w / 2 =
      2-(N L g x v / 2 + N L g y v / 2) := by omega
  refine ⟨at_most_one p,by omega,by omega,?_,cut p,?_,?_,?_⟩
  · rintro (e|e)
    · exact forced p (by omega)
    · have k : N L g x v ≠ N L g y v := by omega
      have hf := forced p.swap k
      exact hf
  · rw [cut p.vw,F.cross _ _ z w t v,l]
  · rw [cut p.zt,F.swap _ _ z v t w,k]
  · rw [cut p.zt.vw,F.reverse _ _ t w z v,k,l]

end Ternary.Active.Refine.PlaneCut
