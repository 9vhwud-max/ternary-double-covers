import Ternary.VioletBlank

/-! The three integral projection calculations. -/
namespace Ternary.Violet
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

theorem three_letters : ∀ v : Letter, v=0 ∨ v=1 ∨ v=2 := by decide +kernel

theorem Ration.zero {f : Letter → Nat} {a : Nat} (q : Ration f 0 a) (v : Letter) :
    f v = 0 := by
  have := q.sum
  rcases three_letters v with rfl|rfl|rfl <;> omega

theorem tightC {f : Letter → Nat} (q : Ration f 6 3) (e : ∀ v, f v % 2 = 0)
    (v : Letter) : f v = 2 := by
  have := q.sum
  have := q.le 0; have := q.le 1; have := q.le 2
  have := e 0; have := e 1; have := e 2
  rcases three_letters v with rfl|rfl|rfl <;> omega

theorem tightJ {m a b f : Letter → Nat} (p : Ration m 65 41)
    (g : Ration b 27 15) (k : Ration f 24 12) (h : ∀ v, Law (m v) (a v) (b v))
    (l : ∀ v, f v ≤ b v) (v : Letter) : b v=9 ∧ 6 ≤ f v := by
  have x := p.sum; have y := g.sum; have z := k.sum
  have x0 := (h 0).floor; have x1 := (h 1).floor; have x2 := (h 2).floor
  have u : m 0 ≤ 22 ∧ m 1 ≤ 22 ∧ m 2 ≤ 22 ∨
      m 0=21 ∧ m 1=21 ∨ m 0=21 ∧ m 2=21 ∨ m 1=21 ∧ m 2=21 := by omega
  have w : b 0=9 ∧ b 1=9 ∧ b 2=9 := by
    rcases u with ⟨r,s,t⟩|⟨r,s⟩|⟨r,s⟩|⟨r,s⟩
    · have := (h 0).small r; have := (h 1).small s; have := (h 2).small t; omega
    · have := (h 0).min r; have := (h 1).min s; omega
    · have := (h 0).min r; have := (h 2).min s; omega
    · have := (h 1).min r; have := (h 2).min s; omega
  have := l 0; have := l 1; have := l 2
  rcases three_letters v with rfl|rfl|rfl <;> omega

theorem sharpA {b r c : Nat} (t : r ≤ 4) (g : b%2=1) (d : r≠1)
    (s : r+c=b) (z : c=0 ∨ c=3) :
    (c=0 ∧ r=3 ∧ b=3) ∨ (c=3 ∧ (r=0 ∨ r=2 ∨ r=4)) := by omega

theorem tightA {b r c : Letter → Nat} (p : Ration r 8 4)
    (q : Ration c 3 3) (g : ∀ v, b v%2 = 1)
    (d : ∀ v, r v ≠ 1) (e : ∀ v, c v ≠ 1) (s : ∀ v, r v+c v=b v) (v : Letter) :
    (b v=3 ∧ r v=3 ∧ c v=0) ∨ (b v=5 ∧ r v=2 ∧ c v=3) := by
  have u := q.sum
  have z (w : Letter) : c w=0 ∨ c w=3 := by
    have := e 0; have := e 1; have := e 2
    rcases three_letters w with rfl|rfl|rfl <;> omega
  have elem (w : Letter) : c w=0 → r w = 3 := by
    have := sharpA (p.le w) (g w) (d w) (s w) (z w)
    omega
  have := s v
  rcases z v with e|e
  · have := elem v; omega
  have := p.sum
  right
  rcases three_letters v with rfl|rfl|rfl
  · have := elem 1 (by omega); have := elem 2 (by omega); omega
  · have := elem 0 (by omega); have := elem 2 (by omega); omega
  · have := elem 0 (by omega); have := elem 1 (by omega); omega

end Ternary.Violet
