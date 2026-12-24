import Ternary.IbisCap

/-! Two ordered copies of each local odd vertex pay for the parity of its global degree. -/
namespace Ternary.Ibis
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora Myrtle

variable {d : Nat} {L : List (Box d)} {s i j k : Fin d} {o : Fin d → Z} {f : Fin d → Fin d}

def plane (F : Fin d → Fin d → Nat) := sumI fun i => sumI (F i)

theorem plane_sum (F G : Fin d → Fin d → Nat) :
    plane (fun i j => F i j + G i j) = plane F + plane G := by
  simp only [plane,sumI_add]

theorem mod_sum (f : Fin d → Nat) : sumI f % 2 ≤ sumI (fun i => f i % 2) := by
  induction d with
  | zero => simp [sumI]
  | succ n ih =>
    have p := ih fun i => f i.succ
    rw [sumI,sumI]
    omega

theorem mod_plane (F : Fin d → Fin d → Nat) :
    plane F % 2 ≤ plane (fun i j => F i j % 2) :=
  Nat.le_trans (mod_sum (fun i => sumI (F i))) (sumI_mono (fun i => mod_sum (F i)))

theorem fold_pair (F G : Fin d → Fin d → Nat)
    (h : ∀ i j, F i j + F j i = G i j + G j i) : plane F = plane G := by
  have u := congrArg plane (funext fun i => funext (h i))
  rw [plane_sum,plane_sum] at u
  have p (A : Fin d → Fin d → Nat) : plane A = plane (fun i j => A j i) := Sora.transpose A
  rw [← p F,← p G] at u
  omega

theorem round_plane (F : Fin d → Fin d → Nat) (z : ∀ j, F j j = 0) :
    2*(plane F % 2) ≤ plane (fun j k => (F j k + F k j) % 2) := by
  let G (j k : Fin d) := if j < k then F j k + F k j else 0
  have p (j k) : F j k + F k j = G j k + G k j := by
    by_cases t : j=k
    · subst k; simp [G,z]
    unfold G; split <;> split <;> omega
  have u : (fun j k => (F j k + F k j)%2) = fun j k => G j k%2 + G k j%2 := by
    funext j k; rw [p]
    unfold G; split <;> split <;> omega
  rw [fold_pair F G p,u,plane_sum]
  have r : plane (fun j k => G j k%2) = plane (fun j k => G k j%2) :=
    Sora.transpose (fun j k => G j k%2)
  have := mod_plane G
  omega

end Ternary.Ibis
