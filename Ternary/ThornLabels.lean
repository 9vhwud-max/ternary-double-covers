import Ternary.ThornJoin

/-! A sorted label test with one unrestricted residual row. -/
namespace Ternary.Thorn
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

structure Label where
  n : Nat
  code : Nat

/-- The cap is supplied even for a row above the shelf. -/
structure Registered (g : Nat) (l : List Nat) (v : Nat) (x : Label) : Prop where
  lo : 21 ≤ x.n
  floor : x.n = 21 → x.code = g
  low : x.n = 22 → x.code ∈ l
  cap : within x.code v = true
  clean : within 0 x.code = true

variable {g v b : Nat} {l : List Nat} {x y z : Label}

abbrev trimmed (l : List Nat) (v : Nat) := l.filter fun t => within t v

theorem Registered.row (p : Registered g l v x) (h : x.n = 22) :
    x.code ∈ trimmed l v := List.mem_filter.mpr ⟨p.low h,p.cap⟩

theorem Registered.goal (p : Registered g l v x) (h : x.n = 21) :
    within g v=true := (p.floor h) ▸ p.cap

theorem Registered.last (p : Registered g l v z)
    {i j : Nat} (e : v+b=i+j+z.code) :
    rest g (trimmed l v) (v+b) b z.n i j = true := by
  have a : within b (i+j) = true := by
    have t := p.cap
    unfold within at t ⊢
    rw [show i+j+170808403787765189503184116671632670848-b =
      v+170808403787765189503184116671632670848-z.code by omega]
    exact t
  have q : within (i+j) (v+b) = true := by
    have t := p.clean
    unfold within at t ⊢
    rw [show v+b+170808403787765189503184116671632670848-(i+j) =
      z.code+170808403787765189503184116671632670848-0 by omega]
    exact t
  simp only [rest,a,q,Bool.true_and,show v+b-(i+j) = z.code by omega]
  have := p.lo
  rcases (show z.n=21 ∨ z.n=22 ∨ 23 ≤ z.n by omega) with d|d|d
  · simp [d,p.floor d]
  · have f := List.contains_iff_mem.mpr (p.row d)
    simp [d,trimmed] at f ⊢
    exact f
  · simp [d]

theorem second_row (a : Registered g l v y) (c : Registered g l v z)
    (d : y.n ≤ z.n) (e : v+b=x.code+y.code+z.code) {can : Bool}
    (t : y.n=21 → can=true) :
    nextRow g (trimmed l v) (v+b) b (y.n+z.n) x.code can = true := by
  have := a.lo
  have r := c.last e
  unfold nextRow
  rw [Bool.or_eq_true,Bool.or_eq_true]
  rcases (show y.n=21 ∨ y.n=22 ∨ 23 ≤ y.n by omega) with h|h|h
  · left; right
    rw [Bool.and_eq_true,show y.n+z.n-21=z.n by omega]
    rw [a.floor h] at r
    exact ⟨t h,r⟩
  · right
    rw [Bool.and_eq_true,show y.n+z.n-22=z.n by omega]
    exact ⟨decide_eq_true (by omega),List.any_eq_true.mpr ⟨_,a.row h,r⟩⟩
  · left; left; exact decide_eq_true (by omega)

theorem accept_order (a : Registered g l v x) (c : Registered g l v y)
    (d : Registered g l v z) (e : v+b=x.code+y.code+z.code)
    (s : x.n ≤ y.n) (t : y.n ≤ z.n) :
    acceptsRow g l v b (x.n+y.n+z.n) = true := by
  have := a.lo
  simp only [acceptsRow,Bool.or_eq_true]
  rcases (show x.n=21 ∨ x.n=22 ∨ 23 ≤ x.n by omega) with h|h|h
  · right; left
    rw [Bool.and_eq_true,show x.n+y.n+z.n-21=y.n+z.n by omega]
    have r := second_row c d t e (can:=true) (fun _ => rfl)
    rw [a.floor h] at r
    exact ⟨a.goal h,r⟩
  · right; right
    rw [Bool.and_eq_true,show x.n+y.n+z.n-22=y.n+z.n by omega]
    exact ⟨decide_eq_true (by omega),List.any_eq_true.mpr ⟨_,a.row h,second_row c d t e (by omega)⟩⟩
  · exact Or.inl (decide_eq_true (by omega))

theorem accept_sum (a : Registered g l v x) (c : Registered g l v y)
    (d : Registered g l v z) (e : v+b=x.code+y.code+z.code) :
    acceptsRow g l v b (x.n+y.n+z.n) = true := by
  rcases (show (x.n ≤ y.n ∧ y.n ≤ z.n) ∨ (x.n ≤ z.n ∧ z.n ≤ y.n) ∨
      (y.n ≤ x.n ∧ x.n ≤ z.n) ∨ (y.n ≤ z.n ∧ z.n ≤ x.n) ∨
      (z.n ≤ x.n ∧ x.n ≤ y.n) ∨ (z.n ≤ y.n ∧ y.n ≤ x.n) by omega)
    with h|h|h|h|h|h
  · exact accept_order a c d e h.1 h.2
  · rw [show x.n+y.n+z.n=x.n+z.n+y.n by omega]
    exact accept_order a d c (by omega) h.1 h.2
  · rw [show x.n+y.n+z.n=y.n+x.n+z.n by omega]
    exact accept_order c a d (by omega) h.1 h.2
  · rw [show x.n+y.n+z.n=y.n+z.n+x.n by omega]
    exact accept_order c d a (by omega) h.1 h.2
  · rw [show x.n+y.n+z.n=z.n+x.n+y.n by omega]
    exact accept_order d a c (by omega) h.1 h.2
  · rw [show x.n+y.n+z.n=z.n+y.n+x.n by omega]
    exact accept_order d c a (by omega) h.1 h.2

end Ternary.Thorn
