import Ternary.WagtailLoose

/-! Six units on centre gaps and eight units on blank gaps, including loose active projections. -/
namespace Ternary.Wagtail
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

def want (s i k : Fin d) := if i=k then 0 else if i=s ∨ k=s then 6 else 8

theorem lit_total (H : Hub L s o) (ik : i ≠ k) (q : Xij L i k=0)
    (v w : Z) (z : ¬blocked s o i k v w) :
    1 ≤ sumI (fun j => lit L s o i j k v w) := by
  have p := row_odd H.double ik v w (safe H ik q z)
  rw [sum_residue] at p
  simp only [lit,z,ite_false]; omega

theorem sum_cells (L : List (Box d)) (s i k : Fin d) (o : Fin d → Z) :
    sumI (fun j => cells L s o i j k) =
    sum3 (fun w => sum3 (fun v => sumI (fun j => lit L s o i j k v w))) := by
  simp only [cells,col,sum3,sumI_add]

theorem centre_floor (H : Hub L s o) (h : s ≠ k) (q : Xij L s k = 0) :
    6 ≤ sumI (fun j => cells L s o s j k) := by
  have p (w) (a : w ≠ o k) : 3 ≤ sum3 (fun v => sumI (fun j => lit L s o s j k v w)) := by
    have z (v) := lit_total H h q v w (by simp [blocked,a,h.symm])
    have := z 0; have := z 1; have := z 2
    simp only [sum3]; omega
  obtain ⟨v,w,a,b,c⟩ := other (o k)
  rw [sum_cells,perm3 _ a b c]
  have := p v a; have := p w b; omega

theorem centre_paid (H : Hub L s o) (h : s ≠ k) (q : Xij L s k = 0) :
    6 ≤ sumI (fun j => offer L s o s j k) := by
  refine Nat.le_trans (centre_floor H h q) (sumI_mono fun j => ?_)
  by_cases e : j=s
  · subst j
    have f (v w) : lit L s o s s k v w = 0 := by
      unfold lit; rw [row_self _ _ _ _ _ _ (.inl rfl)]; split <;> rfl
    simp [cells,col,sum3,f]
  have := cells_local H h q (.inr (.inl rfl)) j
  simpa [base,e] using this

theorem blank_floor (H : Hub L s o) (ik : i ≠ k) (q : Xij L i k=0)
    (a : i ≠ s) (b : k ≠ s) (e : Silent L i k) :
    8 ≤ sumI (fun j => offer L s o i j k) := by
  have g (w) : 3 ≤ sum3 (fun v => sumI (fun j => lit L s o i j k v w)) := by
    have p (v) := lit_total H ik q v w (by simp [blocked,a,b])
    have := p 0; have := p 1; have := p 2
    simp only [sum3]; omega
  have v := sumI_mono (cells_local H ik q (.inl e))
  have z : sumI (base s) = 1 := sumI_delta s
  rw [sumI_add,z,sum_cells,sum3] at v
  have := g 0; have := g 1; have := g 2
  omega

theorem active_paid (H : Hub L s o) (ik : i ≠ k) (q : Xij L i k=0)
    (a : i ≠ s) (b : k ≠ s) (U : Loose L i j k) (t : Active L i j k) :
    8 ≤ sumI (fun j => offer L s o i j k) := by
  obtain ⟨u,p⟩ := choose_aim H i a
  obtain ⟨v,r⟩ := choose_aim H k b
  have ju : j ≠ u := by intro h; subst u; have := p.heavy; have := U.a; omega
  have jv : j ≠ v := by intro h; subst v; have := r.heavy; have := U.rev.a; omega
  have y := loose_paid U t s o
  by_cases f : u=v
  · subst v
    have c := sum_two_le (fun j => offer L s o i j k) ju
    have g := p.heavy; have l := r.heavy; rw [Xij_symm L k] at l
    have z := fork_offer (L:=L) ⟨p.ne,ik,r.ne.symm⟩ q (by omega) (by omega) s o
    have x := fork_two (t:=count L i u k) g l
    omega
  · have c := sum_three_le (fun j => offer L s o i j k) ju jv f
    have g := aim_offer p b ik q o
    have l := aim_offer r a ik.symm ((Xij_symm L _ _).trans q) o
    rw [offer_rev L s o k] at l
    omega

theorem gap_paid (H : Hub L s o) (ik : i ≠ k) (q : Xij L i k=0) :
    want s i k ≤ sumI (fun j => offer L s o i j k) := by
  rw [want,ite_eq_right ik]
  by_cases a : i=s
  · subst i; rw [ite_eq_left (.inl rfl)]; exact centre_paid H ik q
  by_cases b : k=s
  · subst k; rw [ite_eq_left (.inr rfl)]
    simp only [offer_rev L s o i (k:=s)]
    exact centre_paid H ik.symm ((Xij_symm L _ _).trans q)
  rw [ite_eq_right (show ¬ (i=s ∨ k=s) from fun t => t.elim a b)]
  by_cases p : Silent L i k
  · exact blank_floor H ik q a b p
  apply Nat.le_of_not_gt; intro z
  apply p; intro j U t
  exact Nat.not_lt_of_le (active_paid H ik q a b U t) z

end Ternary.Wagtail
