import Ternary.OakHull

/-! Opposite-edge and spoke alternatives, independent of the all-pair multiplicity. -/
namespace Ternary.Oak
open Lower Chart Joint Support Xylem Wren Mallow Nettle
open Active (Modular)
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

def hot (a b : Nat) := (a=0 ∧ b=3) ∨ (a=2 ∧ b=2)

instance (a b : Nat) : Decidable (hot a b) := by unfold hot; infer_instance

def fanOK (k p q r : Nat) : Prop :=
    4 ≤ p ∨ (3 ≤ p ∧ k ≤ q) ∨ (3 ≤ p ∧ k ≤ r) ∨ (k ≤ q ∧ k ≤ r)

private theorem spoke {a k p q r : Nat} (h : hot a k)
    (v : 6 ≤ a + 2*(toll a 0 0 p (capacity k r) + toll a 0 k q (capacity 0 r)))
    (l : p ≤ 3) (u : p < 3 ∨ r < k) : k ≤ q := by
  have z : toll a 0 0 p (capacity k r) = 0 := by
    unfold hot at h
    unfold toll capacity
    repeat' first | split | omega
  rw [z] at v
  unfold hot at h
  unfold toll capacity at v
  repeat' first | split at v | omega

private theorem spoke' {a k p q r : Nat} (h : hot a k)
    (v : 6 ≤ a + 2*(toll a 0 0 p (capacity k r) + toll a 0 k q (capacity 0 r)))
    (w : 6 ≤ a + 2*(toll a 0 0 p (capacity k q) + toll a 0 k r (capacity 0 q))) :
    fanOK k p q r := by
  unfold fanOK
  by_cases t : 4 ≤ p
  · exact .inl t
  by_cases d : p < 3
  · have := spoke h v (by omega) (.inl d)
    have := spoke h w (by omega) (.inl d)
    omega
  by_cases g : k ≤ r
  · omega
  have := spoke h v (by omega) (.inr (by omega))
  omega

abbrev Triple := Nat × Nat × Nat

def covers (e : Triple) (p q r : Nat) : Prop := e.1 ≤ p ∧ e.2.1 ≤ q ∧ e.2.2 ≤ r

def fans (a i j k : Nat) : List Triple :=
  if j=0 ∧ k=0 ∧ hot a i then [(0,0,4),(i,0,3),(0,i,3),(i,i,0)]
  else if i=0 ∧ k=0 ∧ hot a j then [(0,4,0),(j,3,0),(0,3,j),(j,0,j)]
  else if i=0 ∧ j=0 ∧ hot a k then [(4,0,0),(3,k,0),(3,0,k),(0,k,k)]
  else [(0,0,0)]

theorem fan_cover {a i j k p q r : Nat} (g : grid3 a i j k p q r = true) :
    ∃ e ∈ fans a i j k, covers e p q r := by
  simp only [grid3,Bool.and_eq_true,rate3,decide_eq_true_eq] at g
  obtain ⟨⟨gi,gj⟩,gk⟩ := g
  unfold fans
  split
  · rename_i h
    obtain ⟨rfl,rfl,h⟩ := h
    simp only [Nat.mul_zero,Nat.add_zero] at gj gk
    rw [Nat.add_comm (toll _ _ _ _ _)] at gj gk
    have := spoke' h gj gk
    simp [covers]
    unfold fanOK at this
    omega
  split
  · rename_i h
    obtain ⟨rfl,rfl,h⟩ := h
    simp only [Nat.mul_zero,Nat.add_zero] at gi gk
    rw [Nat.add_comm (toll _ _ _ _ _)] at gi
    have := spoke' h gi gk
    simp [covers]
    unfold fanOK at this
    omega
  split
  · rename_i h
    obtain ⟨rfl,rfl,h⟩ := h
    simp only [Nat.mul_zero,Nat.add_zero] at gi gj
    have := spoke' h gi gj
    simp [covers]
    unfold fanOK at this
    omega
  exact ⟨(0,0,0),by simp,by simp [covers]⟩

def cards (a i j k : Nat) : List Triple :=
  if (a+2*(i+j+k))%4=2 ∧ (a=0 → i≠1 ∧ j≠1 ∧ k≠1) then fans a i j k else []

def supply (x : P3) := cards (c30 x) x.1.1.2 x.1.2.1 x.2.1.1

def smaller (x : P3) (e : Triple) := covers e x.1.2.2 x.2.1.2 x.2.2.1

theorem Local.supply_ok {x : P3} (h : Local x) : ∃ e ∈ supply x, smaller x e := by
  unfold supply cards
  rw [ite_eq_left ⟨h.res,h.unit⟩]
  exact fan_cover h.gate

end Ternary.Oak
