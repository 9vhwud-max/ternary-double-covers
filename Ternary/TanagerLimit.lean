import Ternary.TanagerProjection

/-! The unique residual row compatible with the six scalar inequalities. -/
namespace Ternary.Tanager
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {a b c t e u : Nat}

theorem Limit.bound (z : Limit a b c t e u) :
    10943*a+4904*b+1662*c+378*t≤55566 := by
  have y := z.ceil
  have x : 14617*a+8402*b+4324*c+1896*t+528*e≤189810 := by
    have := z.left; omega
  have w : 9273*a+3314*b+452*c+5454≤312*t+240*e := by
    have := z.right; omega
  omega

theorem Limit.low (z : Limit a b c t e u) :
    a=0 ∧ ((b=3 ∧ (c=15 ∨ c=17 ∨ c=19 ∨ c=21)) ∨ (b=5 ∧ c=12)) := by
  have r := z.bound
  have l : 9305*a+3686*b+822*c≤29106 := by have := z.step; omega
  have m : 103194+4271*a≤9490*b+5196*c := by have := z.floor; omega
  have n : 20034≤42199*a+10366*b+120*c := by have := z.rent; omega
  have k := z.mod64
  have p : a=0 ∨ a=2 := by omega
  rcases p with rfl|rfl
  · have q : b=3 ∨ b=5 ∨ b=7 := by omega
    rcases q with rfl|rfl|rfl <;> omega
  omega

theorem Limit.only (z : Limit a b c t e u) :
    a=0 ∧ b=3 ∧ c=15 ∧ t=40 ∧ e=44 ∧ u=72 := by
  have r := z.bound
  rcases z.low with ⟨rfl,⟨rfl,k|k|k|k⟩|⟨rfl,k⟩⟩
  · subst c
    obtain ⟨m,l,p,q,x,y,f⟩ := z
    have k : t=40 ∨ t=42 := by omega
    rcases k with rfl|rfl
    · have i : e=42 ∨ e=44 := by omega
      rcases i with rfl|rfl <;> omega
    omega
  · subst c; obtain ⟨m,l,p,q,x,y,f⟩ := z
    have k : t=33 := by omega
    subst t; omega
  · subst c; obtain ⟨m,l,p,q,x,y,f⟩ := z
    have k : t=24 := by omega
    subst t; omega
  · subst c; obtain ⟨m,l,p,q,x,y,f⟩ := z
    have k : t=15 := by omega
    subst t; omega
  · subst c; obtain ⟨m,l,p,q,x,y,f⟩ := z
    have k : t=29 := by omega
    subst t; omega

end Ternary.Tanager
