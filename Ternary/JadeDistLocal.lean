import Ternary.JadeDistDefs

/-! A disjoint live edge merges into one box. Two intersecting live edges
at a vertex, in the absence of a triple point, force a local compression. -/
namespace Ternary.JadeDist
open Beacon Active.Refine.Foot.Offset.Carrier
set_option maxHeartbeats 2500000
variable {d : Nat} {b c a : Box d}

theorem zero (h : dist b c = 0) : b = c := by
  induction d with
  | zero => cases b;cases c;rfl
  | succ d ih =>
    change (if b.1=c.1 then 0 else 1) + dist b.2 c.2 = 0 at h
    have k : b.1=c.1 := by split at h <;> omega
    exact Prod.ext k (ih (by omega))

theorem self (b : Box d) : dist b b = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (if b.1=b.1 then 0 else 1) + dist b.2 b.2 = 0
    simp [ih]

theorem distinct (h : Edge b c) : b ≠ c := by
  intro e; subst c
  have := h.1; have := self b; omega

private theorem point (s : Side) : ∃ i, s.hit i = 1 := by
  cases s with | one i | omitOne i => revert i;decide

theorem inside (b : Box d) : ∃ x, hit b x = 1 := by
  induction d with
  | zero => exact ⟨(),rfl⟩
  | succ d ih =>
    obtain ⟨i,u⟩ := point b.1
    obtain ⟨x,v⟩ := ih b.2
    exact ⟨(i,x),by simp [hit,u,v]⟩

private theorem mergeSide (s t : Side) (k : 0 < overlapSize s t)
    (u : ¬∃ i, s.hit i = 1 ∧ t.hit i = 1) :
    ∃ j, ∀ i, s.hit i + t.hit i = (Side.omitOne j).hit i := by
  revert k u
  cases s with
  | one i | omitOne i =>
    cases t with
    | one j | omitOne j => revert i j;decide

private theorem tailZero {b c : Box (d+1)} (h : Edge b c) (e : b.1 ≠ c.1) :
    b.2 = c.2 := by
  have q : (if b.1=c.1 then 0 else 1) + dist b.2 c.2 = 1 := h.1
  rw [ite_eq_right e] at q
  exact zero (by omega)

private theorem tailEdge {b c : Box (d+1)} (h : Edge b c) (e : b.1 = c.1) :
    Edge b.2 c.2 := by
  have q : (if b.1=c.1 then 0 else 1) + dist b.2 c.2 = 1 := h.1
  rw [ite_eq_left e] at q
  refine ⟨by omega,?_⟩
  have u := h.2
  rw [together] at u
  exact Nat.pos_of_mul_pos_left u

theorem merge (h : Edge b c) (n : ¬Touch b c) :
    ∃ u : Box d, ∀ x, hit b x + hit c x = hit u x := by
  induction d with
  | zero => exact False.elim (n ⟨(),rfl,rfl⟩)
  | succ d ih =>
    by_cases e : b.1 = c.1
    · obtain ⟨j,w⟩ := point b.1
      have t : ¬Touch b.2 c.2 := by
        rintro ⟨x,p,q⟩
        exact n ⟨(j,x),by simp [hit,w,p],by simp [hit,←e,w,q]⟩
      obtain ⟨u,v⟩ := ih (tailEdge h e) t
      exact ⟨(b.1,u),fun x => by simp only [hit,←e,←Nat.mul_add,v]⟩
    have f := tailZero h e
    have w := h.2
    rw [together] at w
    obtain ⟨x,t⟩ := inside b.2
    have k : ¬∃ i, b.1.hit i = 1 ∧ c.1.hit i = 1 := by
      rintro ⟨i,p,q⟩
      exact n ⟨(i,x),by simp [hit,p,t],by simp [hit,q,←f,t]⟩
    obtain ⟨j,v⟩ := mergeSide b.1 c.1 (Nat.pos_of_mul_pos_right w) k
    exact ⟨(.omitOne j,b.2),fun y => by simp only [hit,←f,←Nat.add_mul,v]⟩

private def other : Side → Side
  | .one i => .omitOne i
  | .omitOne i => .one i

private theorem tile (s t u : Side) (v : ∃ i, s.hit i=1 ∧ t.hit i=1)
    (w : ∃ i, s.hit i=1 ∧ u.hit i=1)
    (n : ¬∃ i, s.hit i=1 ∧ t.hit i=1 ∧ u.hit i=1) :
    ∃ m : Fin 3, ∀ i, s.hit i + t.hit i + u.hit i =
      2*s.hit i + m.val*(other s).hit i := by
  revert v w n
  cases s with
  | one i | omitOne i =>
    cases t with
    | one j | omitOne j =>
      cases u with
      | one k | omitOne k => revert i j k;decide +kernel

private theorem agree {b c : Box (d+1)} (p : Touch b c) :
    (∃ i, b.1.hit i=1 ∧ c.1.hit i=1) ∧ Touch b.2 c.2 := by
  obtain ⟨⟨i,x⟩,h,k⟩ := p
  have w (a b : Nat) (p : a*b=1) : a=1 ∧ b=1 := by
    have : a≠0 := by intro e; simp [e] at p
    have : b≠0 := by intro e; simp [e] at p
    have := Nat.mul_le_mul_left a (show 1≤b by omega)
    have := Nat.mul_le_mul_right b (show 1≤a by omega)
    omega
  simp only [hit] at h k
  have h := w _ _ h;have k := w _ _ k
  exact ⟨⟨i,h.1,k.1⟩,⟨x,h.2,k.2⟩⟩

def Triple (b c a : Box d) := ∃ x, hit b x=1 ∧ hit c x=1 ∧ hit a x=1

theorem compress (h : Edge b c) (k : Edge b a) (u : Touch b c) (v : Touch b a)
    (n : ¬Triple b c a) : ∃ (m : Fin 3) (t : Box d), ∀ x,
      hit b x + hit c x + hit a x = 2*hit b x + m.val*hit t x := by
  induction d with
  | zero => exact False.elim (n ⟨(),rfl,rfl,rfl⟩)
  | succ d ih =>
    obtain ⟨⟨i,e,f⟩,r⟩ := agree u
    obtain ⟨⟨j,g,l⟩,s⟩ := agree v
    by_cases z : b.1 = c.1
    · by_cases y : b.1 = a.1
      · have p : ¬Triple b.2 c.2 a.2 := by
          rintro ⟨x,hb,hc,ha⟩
          exact n ⟨(i,x),by simp [hit,e,hb],by simp [hit,f,hc],by simp [hit,←y,e,ha]⟩
        obtain ⟨m,t,p⟩ := ih (tailEdge h z) (tailEdge k y) r s p
        refine ⟨m,(b.1,t),fun x => ?_⟩
        simp only [hit,←z,←y,←Nat.mul_add,p]
        rw [Nat.mul_add]
        ac_rfl
      have w := tailZero k y
      obtain ⟨x,hb,hc⟩ := r
      exact False.elim (n ⟨(j,x),by simp [hit,g,hb],by simp [hit,←z,g,hc],by simp [hit,l,←w,hb]⟩)
    have q := tailZero h z
    by_cases y : b.1 = a.1
    · obtain ⟨x,hb,ha⟩ := s
      exact False.elim (n ⟨(i,x),by simp [hit,e,hb],by simp [hit,f,←q,hb],by simp [hit,←y,e,ha]⟩)
    have w := tailZero k y
    have p : ¬∃ i, b.1.hit i=1 ∧ c.1.hit i=1 ∧ a.1.hit i=1 := by
      rintro ⟨r,p,t,u⟩
      obtain ⟨x,hb⟩ := inside b.2
      exact n ⟨(r,x),by simp [hit,p,hb],by simp [hit,t,←q,hb],by simp [hit,u,←w,hb]⟩
    obtain ⟨m,t⟩ := tile b.1 c.1 a.1 ⟨i,e,f⟩ ⟨j,g,l⟩ p
    refine ⟨m,(other b.1,b.2),fun x => ?_⟩
    simp only [hit,←q,←w,←Nat.add_mul,t]
    rw [Nat.add_mul]
    ac_rfl

end Ternary.JadeDist
