import Ternary.WagtailCap

/-! The gap inequality summed over all ordered pairs. -/
namespace Ternary.Wagtail
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis
variable {f : Fin d → Fin d}

def seen (L : List (Box d)) (s i k : Fin d) := if Xij L i k=0 then 0 else want s i k

theorem seen_rev (L : List (Box d)) (s i k : Fin d) : seen L s i k = seen L s k i := by
  unfold seen want; rw [Xij_symm L i k]; grind

theorem gross (H : Hub L s o) :
    plane (want s) ≤ plane (seen L s) + sumT (offer L s o) := by
  have g (i k : Fin d) : want s i k ≤ seen L s i k + sumI (fun j => offer L s o i j k) := by
    by_cases e : i=k
    · simp [want,e]
    unfold seen; split
    · next q => rw [Nat.zero_add]; exact gap_paid H e q
    · omega
  have u : plane (want s) ≤ plane (fun i k => seen L s i k + sumI (fun j => offer L s o i j k)) :=
    sumI_mono (fun i => sumI_mono (g i))
  rw [plane_sum] at u
  have z : plane (fun i k => sumI (fun j => offer L s o i j k)) = sumT (offer L s o) :=
    (turnT (offer L s o)).symm
  rwa [z] at u

theorem bill_plane (H : Hub L s o) :
    5*plane (want s) ≤ 5*plane (seen L s) + 5*sumT (reserve L) + 24*C L 3 := by
  have := gross H; have := supply H; omega

theorem plane_mul (a : Nat) (F : Fin d → Fin d → Nat) :
    plane (fun i j => a*F i j) = a*plane F := by simp only [plane,sumI_mul]

theorem p_one (a : Nat) (d : Nat) : sumI (fun _ : Fin d => a) = a*d := by
  simpa only [Nat.mul_one,one_count] using sumI_mul a (fun _ : Fin d => 1)

theorem base_sum (s : Fin d) : sumI (base s) = 1 := sumI_delta s

theorem demand_sum (s : Fin d) : plane (want s) + 12*d = 8*d*d + 4 := by
  have h (i k : Fin d) :
      want s i k + 8*base i k + 2*base s i + 2*base s k = 8 + 4*(base s i*base s k) := by
    unfold base want; grind
  have r := congrArg plane (funext fun i => funext (h i))
  simp only [plane,sumI_add,sumI_mul,p_one,base_sum,Nat.mul_one] at r
  unfold plane
  have v : sumI (fun i => base s i * d) = d := by
    simp only [Nat.mul_comm _ d,sumI_mul,base_sum,Nat.mul_one]
  rw [v] at r
  grind

end Ternary.Wagtail
