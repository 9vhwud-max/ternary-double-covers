import Ternary.NuthatchRounding

/-! A uniform discount on two positive arms, while preserving both target contributions. -/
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

noncomputable def net (L : List (Box d)) (s : Fin d) (o : Fin d → Z) (i j k : Fin d) :=
  if i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ Xij L i k=0 ∧ 0<Xij L i j ∧ 0<Xij L j k then
    wage (Xij L i j) (Xij L j k) (count L i j k)
  else offer L s o i j k

theorem net_rev (L : List (Box d)) (s : Fin d) (o : Fin d → Z) (i j k : Fin d) :
    net L s o i j k = net L s o k j i := by
  have e : count L k j i = count L i j k := by unfold count; rw [cube13 k j]
  unfold net
  rw [offer_rev L s o k j i,e,Xij_symm L k j,Xij_symm L j i,Xij_symm L k i,
      wage_rev (Xij L j k)]
  grind

theorem net_zero (L : List (Box d)) (s : Fin d) (o : Fin d → Z)
    (h : ¬ (Distinct i j k ∧ Xij L i k = 0)) : net L s o i j k = 0 := by
  unfold net; rw [shut L s o h]; split
  · next a => exact (h ⟨⟨a.1,a.2.1,a.2.2.1⟩,a.2.2.2.1⟩).elim
  · rfl

theorem net_fork (D : Distinct i j k) (q : Xij L i k = 0)
    (a : 0 < Xij L i j) (b : 0 < Xij L j k) (s : Fin d) (o : Fin d → Z) :
    net L s o i j k = wage (Xij L i j) (Xij L j k) (count L i j k) := by
  rw [net,ite_eq_left ⟨D.1,D.2.1,D.2.2,q,a,b⟩]

theorem net_strip (P : Strip L i j k) (s : Fin d) (o : Fin d → Z) :
    net L s o i j k = offer L s o i j k := by simp [net,P.right]

theorem net_loose (U : Loose L i j k) (s : Fin d) (o : Fin d → Z) :
    net L s o i j k = offer L s o i j k := by simp [net,U.a]

theorem net_active (U : Loose L i j k) (a : Active L i j k) (s : Fin d) (o : Fin d → Z) :
    net L s o i j k = 4 := by rw [net_loose U,loose_paid U a]

theorem net_aim (p : Aim L s i j) (a : k ≠ s) (ik : i ≠ k) (q : Xij L i k = 0)
    (o : Fin d → Z) : 2 ≤ net L s o i j k := by
  unfold net; split
  · exact wage_one p.heavy
  · exact aim_offer p a ik q o

theorem net_local (H : Hub L s o) (ik : i ≠ k) (q : Xij L i k = 0)
    (e : Silent L i k ∨ i=s ∨ k=s) (j : Fin d) :
    cells L s o i j k ≤ net L s o i j k + base s j := by
  unfold net; split
  · next z => exact sharp_wedge H ⟨z.1,ik,z.2.2.1⟩ q z.2.2.2.2.1 z.2.2.2.2.2
  · exact cells_local H ik q e j

end Ternary.Nuthatch
