import Ternary.DawnFindGrid

namespace Ternary.DawnFind
open Lower CometCore
open Chart
set_option maxHeartbeats 1800000
variable {L : List (Box 2)} {v : Box 2}

theorem volumeSum (h : Rooted L [v]) (x : Window 2) :
    total L (vol x) = 2 * mass x (inner L) + vol x v := by
  have e : tally L = fun t => 2*inner L t + hit v t := by
    funext t;have f := h.odd t
    rw [show tally [v] t = hit v t by simp [tally]] at f
    unfold inner;omega
  rw [←mass_tally,e,mass_add,mass_mul,mass_hit]

private theorem shape (b : Box 2) :
    1 ≤ vol plane b ∧ vol plane b ≤ 4 ∧
    (3 ≤ vol plane b → ∀ i, vol (row i) b % 2 = 0 ∧ vol (col i) b % 2 = 0) ∧
    (vol plane b ≤ 2 → ∃ i, vol (row i) b = 1 ∨ vol (col i) b = 1) := by
  obtain ⟨x,y,z⟩ := b
  cases x with
  | one i | omitOne i =>
    cases y with
    | one j | omitOne j => cases z;revert i j;decide

private theorem capacity (h : Rooted L [v]) :
    2 * mass plane (inner L) + vol plane v ≤ 4*L.length := by
  have p := total_le L (vol plane) (fun _ => 4) (fun b _ => (shape b).2.1)
  rw [volumeSum h,total_const] at p
  exact p

theorem sizeThree (h : Rooted L [v]) (k : L.length = 3) :
    mass plane (inner L) ≤ 4 := by
  have p := capacity h
  have q := (shape v).1
  by_cases z : 3 ≤ vol plane v
  · omega
  obtain ⟨i,u⟩ := (shape v).2.2.2 (by omega)
  have a := volumeSum h plane
  have r := volumeSum h (row i)
  have c := volumeSum h (col i)
  match L with
  | [] => simp at k
  | [_] => simp at k
  | [_,_] => simp at k
  | b :: f :: g :: t =>
    have e : t = [] := by simpa using k
    subst t
    simp only [total_cons] at a r c
    have t (y : Window 2) : total [] (vol y) = 0 := rfl
    rw [t] at a r c
    have x := (shape b).2.1
    have y := (shape f).2.1
    have w := (shape g).2.1
    by_cases m : 5 ≤ mass plane (inner [b,f,g])
    · have eb := (shape b).2.2.1 (by omega) i
      have ef := (shape f).2.2.1 (by omega) i
      have eg := (shape g).2.2.1 (by omega) i
      omega
    omega

private def up (i : Fin 3) (b : Box 2) := b.1.hit i
private def across (i : Fin 3) (b : Box 2) := b.2.1.hit i

private theorem price (b : Box 2) :
    2*(up 0 b + up 1 b + up 2 b + across 0 b + across 1 b + across 2 b) ≤
      4 + vol plane b := by
  obtain ⟨x,y,z⟩ := b
  cases x with
  | one i | omitOne i =>
    cases y with
    | one j | omitOne j => cases z;revert i j;decide

private theorem doubleAt (b : Box 2) (i j : Fin 3) :
    hit b (i,j,()) ≤ up i b ∧ hit b (i,j,()) ≤ across j b := by
  simp only [up,across,hit,Nat.mul_one]
  have y (s : Side) (a : Fin 3) : s.hit a = 0 ∨ s.hit a = 1 := by
    cases s <;> simp [Side.hit] <;> grind
  rcases y b.1 i with p|p <;> rcases y b.2.1 j with q|q <;> rw [p,q] <;> decide

theorem noMatching (h : Rooted L [v]) (k : L.length = 3)
    (e : mass plane (inner L) = 3)
    (a : ∀ i, mass (row i) (inner L) = 1 ∧ mass (col i) (inner L) = 1) : False := by
  have p (i : Fin 3) : 2 ≤ total L (up i) ∧ 2 ≤ total L (across i) := by
    have x (j) : tally L (i,j,()) ≤ total L (up i) :=
      total_le L (fun b => hit b (i,j,())) (up i) (fun b _ => (doubleAt b i j).1)
    have y (j) : tally L (j,i,()) ≤ total L (across i) :=
      total_le L (fun b => hit b (j,i,())) (across i) (fun b _ => (doubleAt b j i).2)
    have z := a i
    simp only [row,col,mass,inner] at z
    have := x 0; have := x 1; have := x 2
    have := y 0; have := y 1; have := y 2
    omega
  have f := total_le L _ _ (fun b _ => price b)
  simp only [total_scale,total_plus,total_const,volumeSum h] at f
  have := p 0;have := p 1;have := p 2
  have := (shape v).2.1
  omega

theorem short (h : Rooted L [v]) (k : L.length = 3) : CometCore.bill L ≤ 8 := by
  have w := good (inner L) (fun t => by unfold inner;have := h.hits t;omega)
  rcases w.2 (sizeThree h k) with b|⟨e,a⟩
  · exact b
  exact False.elim (noMatching h k e a)

theorem four (h : Rooted L [v]) (k : L.length = 4) : CometCore.bill L ≤ 12 := by
  have w := good (inner L) (fun t => by unfold inner;have := h.hits t;omega)
  have p := capacity h
  exact w.1 (by omega)

end Ternary.DawnFind
