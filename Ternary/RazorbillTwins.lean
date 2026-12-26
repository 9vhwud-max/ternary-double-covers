import Ternary.RazorbillCut

/-! Every retained set has distinct exterior rows on each pair of axes. -/
namespace Ternary.Razorbill
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
open Peafowl
variable {α β : Type} {d n r s : Nat}

variable {D : Base α} {T : α → α → Bool} {J : Mask α} {a b : α}

def Twin (T : α → α → Bool) (J : Mask α) (a b : α) : Prop :=
  ∀ i, J i = true → i ≠ a → i ≠ b → T a i = T b i

theorem Twin.other (q : Twin T J a b) (h : Tournament T)
    {i : α} (f : J i = true) (g : i ≠ a) (k : i ≠ b) : T i a = T i b := by
  rw [h.skew g,h.skew k,q i f g k]

theorem Twin.complement (q : Twin T J a b) (h : Tournament T)
    (D : Base α) (g : J a = true) (k : J b = true) (ne : a ≠ b) :
    flow D T J b = !flow D T J a := by
  have e : Bool.xor (flow D T J a) (flow D T J b) = true := by
    have t : Bool.xor (flow D T J a) (flow D T J b) =
        Bool.xor (flow D T (dot b) a) (flow D T (dot a) b) := by
      unfold flow
      rw [← parity_xor,← parity_xor]
      apply parity_congr
      intro i _
      by_cases u : i = a
      · subst i; simp [h.diag,dot,ne,g]
      by_cases v : i = b
      · subst i; simp [h.diag,dot,Ne.symm ne,k]
      cases j : J i
      · simp [dot,u,v]
      · simp [q.other h j u v,dot,u,v]
    rw [t,flow_dot,flow_dot,h.skew ne]
    cases T b a <;> rfl
  cases x : flow D T J a <;> cases y : flow D T J b <;> simp [x,y] at e ⊢

theorem back_dot (D : Base α) (T : α → α → Bool) (i j : α) :
    back D T (dot i) j = T j i :=
  parity_at D.nd (D.full i) (T j)

theorem back_plus (D : Base α) (T : α → α → Bool) (x y : Mask α) (i : α) :
    back D T (plusMask x y) i = Bool.xor (back D T x i) (back D T y i) := by
  unfold back
  rw [← parity_xor]
  apply parity_congr
  intro j _
  unfold plusMask
  cases T i j <;> simp

theorem Tournament.no_twins (h : Tournament T) (k : keep D T J = true)
    (u : J a = true) (v : J b = true) (ne : a ≠ b) (q : Twin T J a b) : False := by
  let Y := plusMask (dot a) (dot b)
  have ya : Y a = true := by simp [Y,dot,plusMask,ne]
  have yb : Y b = true := by simp [Y,dot,plusMask,Ne.symm ne]
  have yz (i : α) (ha : i ≠ a) (hb : i ≠ b) : Y i = false := by
    simp [Y,dot,plusMask,ha,hb]
  have subY : sub Y J := by
    intro i hi
    by_cases c : i = a
    · rwa [c]
    by_cases d : i = b
    · rwa [d]
    rw [yz i c d] at hi; contradiction
  have no : Y ≠ empty α := fun e => by rw [e] at ya; contradiction
  have r := q.complement h D u v ne
  have skew := h.skew ne
  apply no
  by_cases p : T b a = !flow D T J a
  · apply (keep_iff D T J).mp k
    rw [accept_iff]
    refine ⟨subY,?_⟩
    intro i hi
    have m : flow D T Y i = Bool.xor (T a i) (T b i) := by
      unfold Y; rw [flow_plus,flow_dot,flow_dot]
    rw [m]
    by_cases x : i = a
    · subst i; simp [h.diag,ya,p]
    by_cases y : i = b
    · subst i; simp [h.diag,yb,r,skew,p]
    simp [q i hi x y, yz i x y]
  · apply dual D T k subY
    intro i hi
    have m : back D T Y i = Bool.xor (T i a) (T i b) := by
      unfold Y; rw [back_plus,back_dot,back_dot]
    rw [m]
    have g : T b a = flow D T J a := by
      cases x : T b a <;> cases y : flow D T J a <;> simp [x,y] at p ⊢
    by_cases x : i = a
    · subst i; simp [h.diag,ya,skew,g]
    by_cases y : i = b
    · subst i; simp [h.diag,yb,r,g]
    simp [q.other h hi x y, yz i x y]

end Ternary.Razorbill
