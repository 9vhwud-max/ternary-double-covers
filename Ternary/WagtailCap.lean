import Ternary.WagtailReserve

/-! The joint upper bound summed over all ordered triples. -/
namespace Ternary.Wagtail
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

theorem loose_cap (H : Hub L s o) (U : Loose L i j k) :
    Six (offer L s o) i j k ≤ Six (reserve L) i j k + 4*size3 L i j k + 4*extra L i j k := by
  have h : Six (offer L s o) i j k = 4*Six (ticket L s o) i j k := by
    unfold Six
    rw [loose_offer U,loose_offer U.swap,loose_offer U.turn,loose_offer U.swap.rev,
      loose_offer U.turn.rev,loose_offer U.rev]
    omega
  have := U.cap H
  rw [h]; omega

theorem arm_cap (H : Hub L s o) (D : Distinct i j k) (a : 0 < Xij L i j) :
    Sound L s o i j k := by
  by_cases q : Xij L i k = 0
  · by_cases r : Xij L j k = 0
    · exact strip_cap H ⟨D,q,r⟩ a
    · exact two_cap D q a (by omega) s o
  by_cases r : Xij L j k = 0
  · rw [cycle12]
    have t : 0 < Xij L j i := by rw [Xij_symm]; exact a
    exact two_cap ⟨D.1.symm,D.2.2,D.2.1⟩ r t (by omega) s o
  apply reduce D
  rw [shut L s o (i:=i) (j:=j) (k:=k) (fun e => q e.2),
    shut L s o (i:=j) (j:=i) (k:=k) (fun e => r e.2),
    shut L s o (i:=i) (j:=k) (k:=j) (fun e => by omega)]
  omega

theorem plain_cap (H : Hub L s o) (i j k : Fin d) (r : ¬Loose L i j k) :
    Sound L s o i j k := by
  by_cases D : Distinct i j k
  · by_cases a : Xij L i j = 0
    · by_cases b : Xij L i k = 0
      · by_cases c : Xij L j k = 0
        · exact (r ⟨D.1,D.2.1,D.2.2,a,b,c⟩).elim
        rw [cycle12,cycle23]
        exact arm_cap H ⟨D.2.2,D.1.symm,D.2.1.symm⟩ (by omega)
      rw [cycle23]
      exact arm_cap H ⟨D.2.1,D.1,D.2.2.symm⟩ (by omega)
    exact arm_cap H D (by omega)
  have z (i j k : Fin d) (h : ¬ Distinct i j k) : offer L s o i j k = 0 :=
    shut L s o fun t => h t.1
  unfold Sound Six
  unfold Distinct at D z
  rw [z i j k D,z j i k (by grind),z i k j (by grind),z k i j (by grind),
    z j k i (by grind),z k j i (by grind)]
  omega

theorem sound (H : Hub L s o) (i j k : Fin d) :
    Six (offer L s o) i j k ≤ Six (reserve L) i j k + 4*size3 L i j k + 4*extra L i j k := by
  by_cases p : Loose L i j k
  · exact loose_cap H p
  exact Nat.le_trans (plain_cap H i j k p) (Nat.le_add_right _ _)

theorem measured (H : Hub L s o) :
    3*sumT (offer L s o) ≤ 3*sumT (reserve L) + 12*C L 3 + 2*sumT (extra L) := by
  have p := monoT (F:=Six (offer L s o))
    (G:=fun i j k => Six (reserve L) i j k + 4*size3 L i j k + 4*extra L i j k) (sound H)
  rw [Myrtle.addT,Myrtle.addT,Myrtle.mulT,Myrtle.mulT,six_total,six_total,size_total] at p
  omega

theorem supply (H : Hub L s o) :
    5*sumT (offer L s o) ≤ 5*sumT (reserve L) + 24*C L 3 := by
  have t := monoT (F:=fun i j k => 5*extra L i j k) (G:=size3 L) (extra_cost L)
  rw [Myrtle.mulT,size_total] at t
  have := measured H; omega

end Ternary.Wagtail
