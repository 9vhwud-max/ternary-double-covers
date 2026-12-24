import Ternary.WagtailLedger

/-! At one extra rank-two occurrence a single directed edge costs three and meets a four or the centre. -/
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

def residue (L : List (Box d)) (s : Fin d) (f : Fin d → Fin d) (i j : Fin d) :=
  Xij L i j - 2*votes s f i j

theorem residue_rev (L : List (Box d)) (s : Fin d) (f : Fin d → Fin d) (i j : Fin d) :
    residue L s f i j = residue L s f j i := by
  unfold residue; rw [Xij_symm L i j,vote_rev s f i j]

theorem residue_total (H : Hub L s o) (F : Routing L s f) :
    plane (residue L s f) + 4*(d-1) = 2*C L 2 := by
  have h (i j) : residue L s f i j + 2*votes s f i j = Xij L i j :=
    Nat.sub_add_cancel (vote_price H F i j).2.2
  have u := congrArg plane (funext fun i => funext (h i))
  rw [plane_sum,plane_mul,vote_total,← Nat.mul_assoc 2 2] at u
  exact u.trans (sum_Xij L)

theorem two_rows (F : Fin d → Fin d → Nat) (ij : i ≠ j) :
    sumI (F i) + sumI (F j) ≤ plane F := sum_two_le (fun x => sumI (F x)) ij

theorem room_double (L : List (Box d)) (s : Fin d) (f : Fin d → Fin d) (ij : i ≠ j) :
    2*room L s f i j ≤ plane (room L s f) := by
  have u := two_rows (room L s f) ij
  have t := sumI_ge (room L s f i) j
  have v := sumI_ge (room L s f j) i
  rw [room_rev L s f j i] at v; omega

theorem odd_edge (H : Hub L s o) (F : Routing L s f) (ev : (d-1)%2=1)
    (c : C L 2 = 2*(d-1)+1) :
    ∃ i j, i ≠ j ∧ Xij L i j = 3 ∧ votes s f i j=1 ∧
      (j=s ∨ ∃ k, Distinct i j k ∧ Xij L j k=4) := by
  obtain ⟨i,j,p,q⟩ := odd_route ev F
  have ij := (F.aim p).ne
  have a := (F.aim p).heavy
  have v : votes s f i j=1 := by rw [votes,p,q]
  have z := residue_total H F
  have t := two_rows (residue L s f) ij
  have l := sumI_ge (residue L s f i) j
  have r := sumI_ge (residue L s f j) i
  have w := residue_rev L s f i j
  have h : residue L s f i j = Xij L i j - 2 := by rw [residue,v]
  refine ⟨i,j,ij,by omega,v,?_⟩
  by_cases b : j=s
  · exact .inl b
  have jk := (F j b).ne
  have ik : i ≠ f j := by intro e; simp [pick,e,b] at q
  have g := sum_two_le (residue L s f j) ik
  have x : residue L s f j (f j) = 0 := by omega
  have := (F j b).heavy
  have := vote_price H F j (f j)
  unfold residue at x
  exact .inr ⟨f j,⟨ij,ik,jk⟩,by omega⟩

theorem odd_room (H : Hub L s o) (F : Routing L s f) (ev : (d-1)%2=1)
    (c : C L 2 = 2*(d-1)+1) : 2*d ≤ plane (room L s f) := by
  obtain ⟨i,j,ij,t,q,e⟩ := odd_edge H F ev c
  refine Nat.le_trans (Nat.mul_le_mul_left 2 ?_) (room_double L s f ij)
  rw [room,t,account,seen,t,ite_eq_right (by decide),want,ite_eq_right ij,q]
  rcases e with a|⟨k,D,h⟩
  · rw [ite_eq_left (.inr a)]
    have u := rate_bound L i j
    rw [t,show rate 3=2 by decide] at u; omega
  · have := rate_discount D t h; split <;> omega

end Ternary.Wagtail
