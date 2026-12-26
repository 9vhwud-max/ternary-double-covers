import Ternary.NightjarMixed

/-! The least Boolean pattern at which a box is met by a real point. -/
namespace Ternary.Nightjar
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint Gannet
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i : Fin d}
variable {a : Item d} {L : List (Item d)} {α : Type}

def base : {d : Nat} → Point d → Box d → Word Bool d
  | 0,_,_ => ()
  | _+1,r,b => (decide (b.1.hit r.1 = 0),base r.2 b.2)

def pattern : {d : Nat} → Point d → Point d → Word Bool d
  | 0,_,_ => ()
  | _+1,r,x => (decide (x.1 ≠ r.1),pattern r.2 x.2)

theorem base_point (b : Box d) (r : Point d) :
    ∃ x, hit b x = 1 ∧ pattern r x = base r b := by
  induction d with
  | zero => exact ⟨(),rfl,rfl⟩
  | succ d ih =>
    obtain ⟨x,h,e⟩ := ih b.2 r.2
    have c (s : Side) (u : Fin 3) :
        ∃ v, s.hit v = 1 ∧ decide (v ≠ u) = decide (s.hit u = 0) := by
      cases s <;> rename_i a <;> revert u a <;> decide
    obtain ⟨v,t,k⟩ := c b.1 r.1
    refine ⟨(v,x),?_,?_⟩
    · change b.1.hit v * hit b.2 x = 1
      rw [h,t]
    · change (decide (v ≠ r.1),pattern r.2 x) = (decide (b.1.hit r.1 = 0),base r.2 b.2)
      rw [k,e]

theorem base_bid (r : Point d) (b : Box d) : 0 < raw r b (base r b) := by
  induction d with
  | zero => exact (by decide : (0:Int)<1)
  | succ d ih =>
    have c (s : Side) (u : Fin 3) : 0 < cell u s (decide (s.hit u = 0)) := by
      cases s <;> rename_i a <;> revert u a <;> decide
    exact Int.mul_pos (c b.1 r.1) (ih r.2 b.2)

theorem pattern_le (r : Point d) (x : Point d) (b : Box d) (h : hit b x = 1) :
    pop (base r b) ≤ pop (pattern r x) ∧
    (pop (pattern r x) ≤ pop (base r b) → base r b = pattern r x) := by
  induction d with
  | zero => exact ⟨Nat.le_refl _,fun _ => rfl⟩
  | succ d ih =>
    have t := Murre.hit_cases b.2 x.2
    rw [hit] at h
    have e : hit b.2 x.2 = 1 := by
      rcases t with t|t
      · rw [t,Nat.mul_zero] at h; contradiction
      · exact t
    rw [e,Nat.mul_one] at h
    have ⟨v,k⟩ := ih r.2 x.2 b.2 e
    simp only [base,pattern,pop]
    by_cases hx : x.1 = r.1
    · rw [hx] at h
      simp [hx,h,v]; intro p; rw [k p]
    by_cases g : b.1.hit r.1 = 0
    · simp [hx,g,v]; intro p; rw [k p]
    · simp [hx,g];omega

end Ternary.Nightjar
