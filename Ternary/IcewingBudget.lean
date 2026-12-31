import Ternary.IcewingPeel

/-! Exact charge for removing the leading position. -/
namespace Ternary.Icewing
open Cycle Lift
set_option maxHeartbeats 6840000
set_option maxRecDepth 6846

open Rustywing Amberwing Sandwing Windhover Moonlark
variable {d k : Nat} {x y : Pt} {g : Table}

theorem budget {r : Table} {u v : Nat} (w : Extends d g r u v)
    (x : Pt) (m : x.length=d) (i : Hue) :
    tri (fun a => g a (i::x)) = tri (fun a => r a x) + u+2*v := by
  rcases hues i with rfl|rfl|rfl <;> simp [tri,w x m] <;> omega

theorem peel (z : Layer (d+1) k g) :
    ∃ (r : Table) (n u v : Nat), Layer d n r ∧
      k=n+u+2*v ∧ (u=0 ∨ v=0) ∧ Extends d g r u v := by
  obtain ⟨r,u,v,t,y,h⟩ := split_head z
  have b (x : Pt) (p : x.length=d) : k=tri (fun a => r a x) + u+2*v :=
    (z.cover (0::x) (by simp [p])).symm.trans (budget h x p 0)
  have q := b (List.replicate d 0) List.length_replicate
  refine ⟨r,k-(u+2*v),u,v,⟨t,?_⟩,by omega,y,h⟩
  intro x p
  have l := b x p
  omega

theorem join {r : Table} {n u v : Nat} (t : Tracks (d+1) g) (z : Layer d n r)
    (w : Extends d g r u v) : Layer (d+1) (n+u+2*v) g := by
  refine ⟨t,?_⟩
  intro x h
  cases x with
  | nil => cases h
  | cons i x =>
    have h' := Nat.succ.inj h
    rw [budget w x h' i,z.cover _ h']

end Ternary.Icewing
