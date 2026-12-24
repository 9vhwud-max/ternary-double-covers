import Ternary.NuthatchOffer

/-! The reduced payments still cover every gap, even with an active loose projection. -/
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

theorem net_centre (H : Hub L s o) (h : s ≠ k) (q : Xij L s k = 0) :
    6 ≤ sumI (fun j => net L s o s j k) := by
  refine Nat.le_trans (centre_floor H h q) (sumI_mono fun j => ?_)
  by_cases e : j=s
  · subst j
    have f (v w) : lit L s o s s k v w = 0 := by
      unfold lit; rw [row_self _ _ _ _ _ _ (.inl rfl)]; split <;> rfl
    simp [cells,col,sum3,f]
  have := net_local H h q (.inr (.inl rfl)) j
  simpa [base,e] using this

theorem net_blank (H : Hub L s o) (ik : i ≠ k) (q : Xij L i k=0)
    (a : i ≠ s) (b : k ≠ s) (e : Silent L i k) :
    8 ≤ sumI (fun j => net L s o i j k) := by
  have g (w) : 3 ≤ sum3 (fun v => sumI (fun j => lit L s o i j k v w)) := by
    have p (v) := lit_total H ik q v w (by simp [blocked,a,b])
    have := p 0; have := p 1; have := p 2
    simp only [sum3]; omega
  have v := sumI_mono (net_local H ik q (.inl e))
  have z : sumI (base s) = 1 := sumI_delta s
  rw [sumI_add,z,sum_cells,sum3] at v
  have := g 0; have := g 1; have := g 2
  omega

theorem net_joint (H : Hub L s o) (ik : i ≠ k) (q : Xij L i k=0)
    (a : i ≠ s) (b : k ≠ s) (U : Loose L i j k) (t : Active L i j k) :
    8 ≤ sumI (fun j => net L s o i j k) := by
  obtain ⟨u,p⟩ := choose_aim H i a
  obtain ⟨v,r⟩ := choose_aim H k b
  have ju : j ≠ u := by intro h; subst u; have := p.heavy; have := U.a; omega
  have jv : j ≠ v := by intro h; subst v; have := r.heavy; have := U.rev.a; omega
  have y := net_active U t s o
  by_cases f : u=v
  · subst v
    have c := sum_two_le (fun j => net L s o i j k) ju
    have g := p.heavy; have l := r.heavy; rw [Xij_symm L k] at l
    have z := net_fork (L:=L) ⟨p.ne,ik,r.ne.symm⟩ q (by omega) (by omega) s o
    have x := wage_two (t:=count L i u k) g l
    omega
  · have c := sum_three_le (fun j => net L s o i j k) ju jv f
    have g := net_aim p b ik q o
    have l := net_aim r a ik.symm ((Xij_symm L _ _).trans q) o
    rw [net_rev L s o k] at l
    omega

theorem net_paid (H : Hub L s o) (ik : i ≠ k) (q : Xij L i k=0) :
    want s i k ≤ sumI (fun j => net L s o i j k) := by
  rw [want,ite_eq_right ik]
  by_cases a : i=s
  · subst i; rw [ite_eq_left (.inl rfl)]; exact net_centre H ik q
  by_cases b : k=s
  · subst k; rw [ite_eq_left (.inr rfl)]
    simp only [net_rev L s o i (k:=s)]
    exact net_centre H ik.symm ((Xij_symm L _ _).trans q)
  rw [ite_eq_right (show ¬ (i=s ∨ k=s) from fun t => t.elim a b)]
  by_cases p : Silent L i k
  · exact net_blank H ik q a b p
  apply Nat.le_of_not_gt; intro z
  apply p; intro j U t
  exact Nat.not_lt_of_le (net_joint H ik q a b U t) z

theorem net_gross (H : Hub L s o) :
    plane (want s) ≤ plane (seen L s) + sumT (net L s o) := by
  have g (i k : Fin d) : want s i k ≤ seen L s i k + sumI (fun j => net L s o i j k) := by
    by_cases e : i=k
    · simp [want,e]
    unfold seen; split
    · next q => rw [Nat.zero_add]; exact net_paid H e q
    · omega
  have u : plane (want s) ≤ plane (fun i k => seen L s i k + sumI (fun j => net L s o i j k)) :=
    sumI_mono (fun i => sumI_mono (g i))
  rw [plane_sum] at u
  have z : plane (fun i k => sumI (fun j => net L s o i j k)) = sumT (net L s o) :=
    (turnT (net L s o)).symm
  rwa [z] at u

end Ternary.Nuthatch
