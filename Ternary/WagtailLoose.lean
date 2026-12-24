import Ternary.WagtailOffers

/-! A silent gap is priced by its cells, as is every gap incident to the centre. -/
namespace Ternary.Wagtail
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

theorem loose_paid (U : Loose L i j k) (a : Active L i j k) (s : Fin d) (o : Fin d → Z) :
    offer L s o i j k = 4 := by
  rw [loose_offer U,U.ticket_eq,ite_eq_left a]

theorem inactive (H : Hub L s o) (U : Loose L i j k) (e : ¬ Active L i j k)
    (v w : Z) (p : 0 < lit L s o i j k v w) : j=s ∧ v=o i := by
  have r : row L i k j v w % 2 = 1 := by
    have := lit_le (L:=L) (s:=s) (o:=o) (i:=i) (j:=j) (k:=k) (v:=v) (w:=w)
    omega
  by_cases t : j=s ∧ v=o i
  · exact t
  rw [U.face_row H v w (fun a b => t ⟨a,b⟩)] at r
  exact (e ⟨v,w,r⟩).elim

private theorem at_one (p : Z → Nat) (a : Z) (z : ∀ v, 0 < p v → v=a) :
    sum3 p = p a := by
  obtain ⟨v,w,h,g,t⟩ := other a
  rw [perm3 _ h g t]
  have f : ¬0 < p v := fun e => h (z v e)
  have q : ¬0 < p w := fun e => g (z w e)
  omega

theorem loose_cold (H : Hub L s o) (U : Loose L i j k) (e : ¬ Active L i j k) :
    cells L s o i j k ≤ base s j := by
  have r (w : Z) : col L s o i j k w = lit L s o i j k (o i) w :=
    at_one _ (o i) fun v p => (inactive H U e v w p).2
  have g (w : Z) (p : 0 < col L s o i j k w) : w=o k := by
    rw [r,lit_rev] at p
    exact (inactive H U.rev (fun x => e x.rev) w _ p).2
  rw [cells,at_one _ (o k) g,r]
  by_cases x : 0 < lit L s o i j k (o i) (o k)
  · rw [base,ite_eq_left (inactive H U e _ _ x).1]
    unfold lit; split <;> omega
  omega

theorem loose_centre (H : Hub L s o) (U : Loose L s j k) : cells L s o s j k ≤ 4 := by
  have h (w) : col L s o s j k w ≤ 2 := by
    apply col_even_cap
    simp only [fun v => U.face_row H v w (fun e => (U.ij e.symm).elim)]
    simp only [face_flip (i:=s) (k:=k)]
    rw [face_sum L _ k s w 1 (fun _ => cube_first)]
    omega
  obtain ⟨v,w,a,b,c⟩ := other (o k)
  rw [cells,perm3 _ a b c,col_blocked]
  have := h v; have := h w; omega

theorem cells_local (H : Hub L s o) (ik : i ≠ k) (q : Xij L i k = 0)
    (e : Silent L i k ∨ i=s ∨ k=s) (j : Fin d) :
    cells L s o i j k ≤ offer L s o i j k + base s j := by
  by_cases r : j=i ∨ j=k
  · have f (v w) : lit L s o i j k v w = 0 := by
      unfold lit; rw [row_self _ _ _ _ _ _ r]; split <;> rfl
    simp [cells,col,sum3,f]
  have D : Distinct i j k := ⟨fun h => r (.inl h.symm),ik,fun h => r (.inr h)⟩
  by_cases z : Xij L i j=0 ∧ Xij L j k=0
  · have U : Loose L i j k := ⟨D.1,ik,D.2.2,z.1,q,z.2⟩
    by_cases p : Active L i j k
    · rw [loose_paid U p]
      rcases e with b|a|a
      · exact (b j U p).elim
      · subst i; have := loose_centre H U; omega
      · subst k; rw [cells_rev]; have := loose_centre H U.rev; omega
    · have := loose_cold H U p; omega
  rw [plain L s o D q,ite_eq_right z]
  split
  · next t => exact wedge H D q t.1 t.2
  · omega

end Ternary.Wagtail
