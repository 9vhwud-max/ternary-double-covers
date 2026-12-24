import Ternary.WagtailAim

/-! An offer to a missing pair, determined only by the three supports and the row parities. -/
namespace Ternary.Wagtail
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

noncomputable def offer (L : List (Box d)) (s : Fin d) (o : Fin d → Z) (i j k : Fin d) :=
  if i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ Xij L i k = 0 then
    if Xij L i j = 0 ∧ Xij L j k = 0 then 4*ticket L s o i j k
    else if 0 < Xij L i j ∧ 0 < Xij L j k then
      forkPay (Xij L i j) (Xij L j k) (count L i j k)
    else cells L s o i j k - base s j
  else 0

theorem shut (L : List (Box d)) (s : Fin d) (o : Fin d → Z)
    (h : ¬ (Distinct i j k ∧ Xij L i k = 0)) : offer L s o i j k = 0 := by
  unfold offer; exact ite_eq_right fun a => h ⟨⟨a.1,a.2.1,a.2.2.1⟩,a.2.2.2⟩

theorem plain (L : List (Box d)) (s : Fin d) (o : Fin d → Z) (D : Distinct i j k)
    (q : Xij L i k = 0) :
    offer L s o i j k = if Xij L i j = 0 ∧ Xij L j k = 0 then 4*ticket L s o i j k
      else if 0 < Xij L i j ∧ 0 < Xij L j k then
        forkPay (Xij L i j) (Xij L j k) (count L i j k)
      else cells L s o i j k - base s j := by
  unfold offer; rw [ite_eq_left ⟨D.1,D.2.1,D.2.2,q⟩]

theorem loose_offer (U : Loose L i j k) (s : Fin d) (o : Fin d → Z) :
    offer L s o i j k = 4*ticket L s o i j k := by
  rw [plain L s o ⟨U.ij,U.ik,U.jk⟩ U.b,ite_eq_left ⟨U.a,U.c⟩]

theorem fork_offer (D : Distinct i j k) (q : Xij L i k = 0)
    (a : 0 < Xij L i j) (b : 0 < Xij L j k) (s : Fin d) (o : Fin d → Z) :
    offer L s o i j k = forkPay (Xij L i j) (Xij L j k) (count L i j k) := by
  rw [plain L s o D q,ite_eq_right (by omega),ite_eq_left ⟨a,b⟩]

theorem strip_offer (P : Strip L i j k) (a : 0 < Xij L i j) (s : Fin d) (o : Fin d → Z) :
    offer L s o i j k = cells L s o i j k - base s j := by
  rw [plain L s o P.dist P.left,P.right,ite_eq_right (by omega),ite_eq_right (by omega)]

theorem offer_rev (L : List (Box d)) (s : Fin d) (o : Fin d → Z) (i j k : Fin d) :
    offer L s o i j k = offer L s o k j i := by
  by_cases e : Distinct i j k ∧ Xij L i k = 0
  · obtain ⟨D,q⟩ := e
    have h : Distinct k j i := ⟨D.2.2.symm,D.2.1.symm,D.1.symm⟩
    rw [plain L s o D q,plain L s o h ((Xij_symm L _ _).trans q),Xij_symm L k j,
      Xij_symm L j i,cells_rev (i:=k),fork_swap (Xij L j k)]
    have f : count L k j i = count L i j k := by unfold count; rw [cube13 k j]
    rw [f]
    by_cases z : Xij L i j = 0 ∧ Xij L j k = 0
    · have U : Loose L i j k := ⟨D.1,D.2.1,D.2.2,z.1,q,z.2⟩
      rw [ite_eq_left z,ite_eq_left ⟨z.2,z.1⟩,U.ticket_rev]
    grind
  · rw [shut L s o e,shut]
    intro x
    exact e ⟨⟨x.1.2.2.symm,x.1.2.1.symm,x.1.1.symm⟩,(Xij_symm L _ _).trans x.2⟩

theorem aim_offer (p : Aim L s i j) (a : k ≠ s) (ik : i ≠ k) (q : Xij L i k = 0)
    (o : Fin d → Z) : 2 ≤ offer L s o i j k := by
  have z := p.heavy
  have D : Distinct i j k := ⟨p.ne,ik,fun e => by subst j; omega⟩
  by_cases b : 0 < Xij L j k
  · rw [fork_offer D q (by omega) b]; exact fork_one z
  rw [strip_offer ⟨D,q,by omega⟩ (by omega)]
  have := p.visible D a o; omega

end Ternary.Wagtail
