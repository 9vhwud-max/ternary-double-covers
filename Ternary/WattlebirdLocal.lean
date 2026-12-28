import Ternary.WattlebirdColumns

/-! Every triple pays at most twenty-four over its six permutations. -/
namespace Ternary.Wattlebird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Wagtail Ibis

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {f : Fin d → Fin d}

def pos (L : List (Box d)) (i j : Fin d) := if Xij L i j=0 then 0 else 1

theorem rev_pos (L : List (Box d)) (i j : Fin d) : pos L i j=pos L j i := by
  unfold pos; rw [Xij_symm L i j]

theorem rev_clip (L : List (Box d)) (s : Fin d) (o : Fin d → Z) (i j k : Fin d) :
    clipped L s o i j k=clipped L s o k j i := by
  unfold clipped; rw [offer_rev L s o i j]

theorem balance (H : Hub L s o) (i j k : Fin d) :
    clipped L s o i j k+4*pos L i k≤4+2*pos L i j+2*pos L j k := by
  by_cases D : Distinct i j k ∧ Xij L i k=0
  · obtain ⟨D,q⟩ := D
    by_cases a : Xij L i j=0
    · by_cases b : Xij L j k=0
      · have U : Loose L i j k := ⟨D.1,D.2.1,D.2.2,a,q,b⟩
        rw [clipped,loose_offer U,U.ticket_eq]
        unfold pos; split <;> grind
      have c : 0<Xij L k j := by rw [Xij_symm L k]; omega
      have P : Strip L k j i :=
        ⟨⟨D.2.2.symm,D.2.1.symm,D.1.symm⟩,(Xij_symm L k i).trans q,(Xij_symm L j i).trans a⟩
      rw [rev_clip L s o i j k]
      have := strip_six H P c
      simp [pos,q,a,b]; omega
    by_cases b : Xij L j k=0
    · have := strip_six H (show Strip L i j k from ⟨D,q,b⟩) (by omega)
      simp [pos,q,a,b]; omega
    simp [clipped,pos,a,b,q]; omega
  rw [clipped,shut L s o D]
  unfold pos; grind

theorem cap24 (H : Hub L s o) (i j k : Fin d) :
    Six (clipped L s o) i j k≤24 := by
  have a := balance H i j k
  have b := balance H j i k
  have c := balance H i k j
  rw [rev_pos L j i] at b
  rw [rev_pos L k j] at c
  rw [Six,rev_clip L s o k i j,rev_clip L s o j k i,rev_clip L s o k j i]
  omega

end Ternary.Wattlebird
