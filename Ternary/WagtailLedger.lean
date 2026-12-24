import Ternary.WagtailRouting

/-! A common rank-two budget and its unspent part on each ordered edge. -/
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

def account (L : List (Box d)) (s : Fin d) (f : Fin d → Fin d) (i j : Fin d) :=
  seen L s i j + 4*votes s f i j + sumI (reserve L i j)

def room (L : List (Box d)) (s : Fin d) (f : Fin d → Fin d) (i j : Fin d) :=
  (d+2)*Xij L i j - account L s f i j

theorem room_rev (L : List (Box d)) (s : Fin d) (f : Fin d → Fin d) (i j : Fin d) :
    room L s f i j = room L s f j i := by
  have u : reserve L i j = reserve L j i := funext (reserve_rev L i j)
  unfold room account
  rw [seen_rev L s i,vote_rev s f i,u,Xij_symm L i j]

theorem rate_bound (L : List (Box d)) (i j : Fin d) :
    sumI (reserve L i j) + 2*rate (Xij L i j) ≤ d*rate (Xij L i j) := by
  by_cases t : i=j
  · subst j; unfold reserve; simp [Xij,slice,rate,sumI_zero]
  have e := without2 (fun _ => rate (Xij L i j)) t
  rw [p_one,Nat.mul_comm (rate _)] at e
  have q : sumI (reserve L i j) ≤
      sumI (fun k => if k=i ∨ k=j then 0 else rate (Xij L i j)) := by
    apply sumI_mono; intro k; unfold reserve slice; split <;> omega
  omega

theorem rate_discount (D : Distinct i j k) (a : Xij L i j=3) (b : Xij L j k=4) :
    sumI (reserve L i j)+6 ≤ 2*d := by
  have t (l) : reserve L i j l +
      2*base i l + 2*base j l + 2*base k l ≤ 2*1 := by
    by_cases h : l=k
    · subst l
      simp [reserve,slice,a,b,base,rate,D.2.1.symm,D.2.2.symm]
    unfold reserve base slice
    have := D.1
    rw [a,show rate 3 = 2 by decide]
    grind
  have u := sumI_mono t
  rw [sumI_add,sumI_add,sumI_add,sumI_mul,sumI_mul,sumI_mul,
    base_sum,base_sum,base_sum,sumI_mul,one_count] at u
  omega

theorem solvent (hd : 4 ≤ d) (H : Hub L s o) (F : Routing L s f) (i j : Fin d) :
    account L s f i j ≤ (d+2)*Xij L i j := by
  obtain ⟨u,h,v⟩ := vote_price H F i j
  have e := rate_bound L i j
  unfold account
  by_cases z : Xij L i j=1
  · have g : i=s ∨ j=s := by
      by_cases t : i=j
      · subst j; simp [Xij] at z
      by_cases p : i=s
      · exact .inl p
      by_cases q : j=s
      · exact .inr q
      exact (no_unit H t p q z).elim
    have l : seen L s i j ≤ 6 := by unfold seen want; grind
    rw [z,show rate 1=0 by decide,Nat.mul_zero] at e
    rw [z,Nat.mul_one]; omega
  have t : seen L s i j + 4*votes s f i j ≤ 4*Xij L i j := by
    have w : seen L s i j ≤ 8 := by unfold seen want; split <;> grind
    by_cases x : Xij L i j=0
    · rw [seen,ite_eq_left x]; omega
    by_cases y : 0 < votes s f i j
    · have := h y; omega
    omega
  have g := Nat.mul_le_mul_left (d-2) (show rate (Xij L i j) ≤ Xij L i j by unfold rate; omega)
  have eq (p : Nat) : (d-2)*p + 2*p = d*p := by rw [← Nat.add_mul,Nat.sub_add_cancel (by omega)]
  have := eq (rate (Xij L i j)); have := eq (Xij L i j)
  rw [Nat.add_mul]
  omega

theorem ledger (hd : 4 ≤ d) (H : Hub L s o) (F : Routing L s f) :
    plane (seen L s) + 8*(d-1) + sumT (reserve L) + plane (room L s f) =
      (d+2)*(2*C L 2) := by
  have g (i j) : account L s f i j + room L s f i j = (d+2)*Xij L i j :=
    Nat.add_sub_of_le (solvent hd H F i j)
  have e := congrArg plane (funext fun i => funext (g i))
  unfold account at e
  rw [plane_sum,plane_sum,plane_sum,plane_mul,plane_mul,vote_total] at e
  have h : plane (Xij L) = 2*C L 2 := sum_Xij L
  rw [h,← Nat.mul_assoc 4 2] at e
  exact e

end Ternary.Wagtail
