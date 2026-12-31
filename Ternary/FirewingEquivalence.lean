import Ternary.FirewingUnique

/-! Existence and uniqueness of the reduced table form. -/
namespace Ternary.Firewing
open Cycle Lift
set_option maxHeartbeats 6860000
set_option maxRecDepth 6866

open Rustywing Amberwing Sandwing Windhover Moonlark Icewing Riverlark
variable {d k : Nat} {x y : Pt} {g : Table}



def Represents (d k : Nat) (g : Table) (B : Hue → Nat) (ws : Weights) :=
  ws.length=d ∧ normed ws ∧ weight B ws=k ∧
    ∀ (a : Hue) (x : Pt), x.length=d → g a x=formula B ws a x

theorem only_one {B C : Hue → Nat} {us vs : Weights}
    (p : Represents d k g B us) (q : Represents d k g C vs) :
    B=C ∧ us=vs := by
  refine identify (p.1.trans q.1.symm) p.2.1 q.2.1 ?_
  intro a x h
  exact (p.2.2.2 a x (h.trans p.1)).symm.trans (q.2.2.2 a x (h.trans p.1))

theorem characterize : Layer d k g ↔ ∃ B ws, Represents d k g B ws := by
  constructor
  · exact normalized
  rintro ⟨B,ws,l,_,w,h⟩
  subst d k
  have v := Riverlark.valid B ws
  constructor
  · intro a x y m n p
    rw [h a x m,h a y n]
    exact v.track a x y m n p
  intro x m
  simp only [h _ x m]
  exact v.cover x m

theorem canonical_table {L : List Tile} (t : 1≤d) (u : ∀ b∈L, Canonical b)
    (p : ∀ x : Pt, x.length=d → sumAt L x = k) :
    ∃ B ws, Represents d k (lookup L) B ws ∧
      ∀ C vs, Represents d k (lookup L) C vs → B=C ∧ ws=vs := by
  obtain ⟨B,ws,h⟩ := characterize.mp (from_flat t u p)
  exact ⟨B,ws,h,fun _ _ q => only_one h q⟩

end Ternary.Firewing
