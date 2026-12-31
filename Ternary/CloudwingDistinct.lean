import Ternary.CloudwingThin

/-! Distinct witnesses inside one ordered histogram. -/
namespace Ternary.Cloudwing
open Cycle Lift
set_option maxHeartbeats 6650000
set_option maxRecDepth 6656

open Rustywing Amberwing Greenbrow Nightbird Emutail Rosetail Sandwing Windhover Dryad
variable {d : Nat} {L : List Tile} {b : Tile} {x y : Pt}

def Profile (i j k : Nat) (x : Pt) :=
  x.count 0=i ∧ x.count 1=j ∧ x.count 2=k

theorem same {i j k : Nat} (p : Profile i j k x) (q : Profile i j k y) :
    ∀ a, x.count a = y.count a := by
  intro a
  unfold Profile at *
  rcases hues a with rfl|rfl|rfl <;> omega

theorem transport {A B : List Tile} (f : Tile → Nat) (p : A.Perm B) :
    (A.map f).sum = (B.map f).sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons,List.sum_cons,ih]
  | swap _ _ _ => simp only [List.map_cons,List.sum_cons]; omega
  | trans _ _ ih iq => exact ih.trans iq

theorem at_most_once {i j k : Nat} {X : List Pt}
    (p : ∀ x∈X, Profile i j k x) (u : X.Nodup)
    (h : ∀ x∈X, ∃ b∈L, Special b ∧ rank b ≤ 1 ∧ inc b x = 1) :
    X.length ≤ (L.map specialCost).sum := by
  induction X generalizing L with
  | nil => exact Nat.zero_le _
  | cons x X ih =>
    obtain ⟨n,a⟩ := List.nodup_cons.mp u
    obtain ⟨b,g,v,r,w⟩ := h x (by simp)
    have e := List.perm_cons_erase g
    have m : ∀ y∈X, Profile i j k y := fun y k => p y (List.mem_cons_of_mem _ k)
    have z : ∀ y∈X, ∃ c ∈ L.erase b, Special c ∧ rank c ≤ 1 ∧ inc c y = 1 := by
      intro y t
      obtain ⟨c,l,j⟩ := h y (List.mem_cons_of_mem _ t)
      have f : c≠b := by
        intro eq
        subst c
        have xy := thin_injective r w j.2.2 (same (p x (by simp)) (m y t))
        exact n (xy.symm ▸ t)
      exact ⟨c,(List.mem_cons.mp (e.mem_iff.mp l)).resolve_left f,j⟩
    have k := ih m a z
    rw [transport specialCost e,List.map_cons,List.sum_cons,
      show specialCost b=1 by simp [specialCost,v],List.length_cons]
    omega

end Ternary.Cloudwing
