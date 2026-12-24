import Ternary.TiliaRate

/-! An exact occurrence-price frontier and its first attainment in dimension. -/
namespace Ternary.Tilia
open Lower Chart FiberPair Junco
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

open Elm CometCore

variable {d m t x : Nat}

def Tight (d m : Nat) := ∃ t, Atlas d m t ∧ Rate d m t

theorem tight_seeds (r : Nat) (h : r < 7) : Tight (need r) (r+2) := by
  have w : Atlas 2 4 4 := Atlas.join (by decide) (by decide) Atlas.triangle Atlas.triangle
  have u : Atlas 3 6 18 := .normal (by decide) (by decide)
  rcases (show r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,.point,by unfold Rate;decide⟩
  · exact ⟨1,.triangle,by unfold Rate;decide⟩
  · exact ⟨4,w,by unfold Rate;decide⟩
  · exact ⟨12,Atlas.join (by decide) (by decide) w Atlas.triangle,by unfold Rate;decide⟩
  · exact ⟨18,u,by unfold Rate;decide⟩
  · exact ⟨44,Atlas.join (by decide) (by decide) u Atlas.triangle,by unfold Rate;decide⟩
  · exact ⟨56,.normal (by decide) (by decide),by unfold Rate;decide⟩

theorem Tight.step (h : Tight d m) : Tight (d+4) (m+7) := by
  obtain ⟨t,r,p⟩ := h
  have a := r.min
  have b := r.realize.join attained_affine a (by decide)
  rw [show m+9-2=m+7 by omega] at b
  refine ⟨_,exact_spectrum.mpr ⟨by omega,b⟩,?_⟩
  have f : fee (m+7-2) = fee (m-2) := congrArg fine (by omega : (m+7-2)%7 = (m-2)%7)
  unfold Rate at *
  rw [f,Nat.pow_add]
  grind

theorem Tight.pad (h : Tight d m) (k : Nat) : Tight (d+k) m := by
  induction k with
  | zero => exact h
  | succ k ih =>
    obtain ⟨t,r,p⟩ := ih
    refine ⟨_,r.idle,?_⟩
    unfold Rate at *
    rw [←Nat.add_assoc,Nat.pow_succ];grind

theorem tight_min (x : Nat) : Tight (need x) (x+2) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x < 7
    · exact tight_seeds x h
    have b := (ih (x-7) (by omega)).step
    have e : need (x-7) + 4 = need x := by
      unfold need;rw [show (x-7)%7=x%7 by omega];omega
    rw [e,show x-7+2+7=x+2 by omega] at b
    exact b

theorem frontier (m d : Nat) (a : 2 ≤ m) :
    (∃ G : List (Box d), Pure G ∧ Twice G ∧ G.length = m ∧
      28*CometCore.bill G + (36+fee (m-2))*2^d = 32*m*2^d) ↔ need (m-2) ≤ d := by
  constructor
  · rintro ⟨G,p,h,rfl,b⟩
    exact (corrected p h (by omega)).2 b
  intro q
  have e := (tight_min (m-2)).pad (d-need (m-2))
  rw [Nat.add_sub_of_le q,Nat.sub_add_cancel a] at e
  obtain ⟨t,l,r⟩ := e
  obtain ⟨G,p,h,w,f⟩ := l.realize
  exact ⟨G,p,h,w,by unfold Rate at r;grind⟩

end Ternary.Tilia
