import Ternary.NuthatchSolo

/-! All triples and the resulting ordered sum. -/
namespace Ternary.Nuthatch
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis
variable {f : Fin d → Fin d}

open Wagtail

theorem positive_bill (H : Hub L s o) (F : Routing L s f) (D : Distinct i j k) (a : 0 < Xij L i j) :
    Bill L s o f i j k := by
  by_cases q : Xij L i k = 0
  · by_cases r : Xij L j k = 0
    · exact strip_bill H F ⟨D,q,r⟩ a
    · exact fork_bill F D q a (by omega) o
  by_cases r : Xij L j k = 0
  · rw [bill12]
    have t : 0 < Xij L j i := by rw [Xij_symm]; exact a
    exact fork_bill F ⟨D.1.symm,D.2.2,D.2.1⟩ r t (by omega) o
  apply bill_of D
  rw [net_zero L s o (i:=i) (j:=j) (k:=k) (fun e => q e.2),
    net_zero L s o (i:=j) (j:=i) (k:=k) (fun e => r e.2),
    net_zero L s o (i:=i) (j:=k) (k:=j) (fun e => by omega)]
  omega

theorem bill (H : Hub L s o) (F : Routing L s f) (i j k : Fin d) :
    Bill L s o f i j k := by
  by_cases D : Distinct i j k
  · by_cases a : Xij L i j = 0
    · by_cases b : Xij L i k = 0
      · by_cases c : Xij L j k = 0
        · exact loose_bill H ⟨D.1,D.2.1,D.2.2,a,b,c⟩ f
        rw [bill12,bill23]
        exact positive_bill H F ⟨D.2.2,D.1.symm,D.2.1.symm⟩ (by omega)
      rw [bill23]
      exact positive_bill H F ⟨D.2.1,D.1,D.2.2.symm⟩ (by omega)
    exact positive_bill H F D (by omega)
  have z (i j k : Fin d) (h : ¬ Distinct i j k) : net L s o i j k = 0 :=
    net_zero L s o fun t => h t.1
  unfold Bill Six
  unfold Distinct at D z
  rw [z i j k D,z j i k (by grind),z i k j (by grind),z k i j (by grind),
    z j k i (by grind),z k j i (by grind)]
  omega

theorem paid (H : Hub L s o) (F : Routing L s f) :
    15*sumT (net L s o) ≤ 15*sumT (budget L s f) + 60*C L 3 + 2*sumT (premium L s) := by
  have p := monoT (F:=fun i j k => 5*Six (net L s o) i j k)
    (G:=fun i j k => 5*Six (budget L s f) i j k + 20*size3 L i j k + 4*premium L s i j k)
    (bill H F)
  rw [Myrtle.addT,Myrtle.addT,Myrtle.mulT,Myrtle.mulT,Myrtle.mulT,Myrtle.mulT,
    six_total,six_total,size_total] at p
  omega

end Ternary.Nuthatch
