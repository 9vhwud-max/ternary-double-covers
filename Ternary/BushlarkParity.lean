import Ternary.BushlarkCosts

/-! The full parity bonus holds for every odd pair count in even dimension. -/
namespace Ternary.Bushlark
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Wagtail Ibis Wattlebird

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {f : Fin d → Fin d}

theorem unreturned (hd : 6≤d) (H : Hub L s o) (F : Routing L s f)
    (c : C L 2%2=1) (p : pick s f i j=1) (q : pick s f j i=0) :
    2*d≤plane (room L s f) := by
  have ij := (F.aim p).ne
  have a := (F.aim p).heavy
  have v : votes s f i j=1 := by rw [votes,p,q]
  have r := raw L s f (by omega) i j
  have u := blank_cost L s i j
  have b := room_double L s f ij
  by_cases w : Xij L i j%2=1
  · rw [w,Nat.mul_one] at r
    by_cases e : Xij L i j=3
    · by_cases j₀ : j=s
      · have : seen L s i j≤6 := by unfold seen want; grind
        omega
      have jk := (F j j₀).ne
      have ik : i ≠ f j := by intro ee; simp [pick,ee,j₀] at q
      by_cases z : Xij L j (f j)=4
      · have t := rate_discount ⟨ij,ik,jk⟩ e z
        have g : d≤room L s f i j := by
          unfold room account
          rw [v,e]; omega
        omega
      have h := (F j j₀).heavy
      have := cost4 hd H F j (f j) (by omega)
      have := two_edges L s f ij jk ⟨.inl ij,.inl ik⟩
      omega
    omega
  obtain ⟨k,l,kl,z⟩ := odd_support L c
  have t : Apart i j k l := by
    have x := Xij_symm L k l
    unfold Apart
    grind
  have := two_edges L s f ij kl t
  have := cost4 hd H F i j (.inr (.inr v))
  have := odd_cost (by omega) H F kl z
  omega

/-- No minimality requirement on the number of edges. -/
theorem parity_room (hd : 6≤d) (ev : d%2=0) (H : Hub L s o) (F : Routing L s f)
    (c : C L 2%2=1) : 2*d≤plane (room L s f) := by
  obtain ⟨i,j,p,q⟩ := odd_route (by omega) F
  exact unreturned hd H F c p q

theorem odd_rank (hd : 6≤d) (ev : d%2=0) (h : Double L)
    (a : C L 0=0) (b : C L 1=3) (c : C L 2%2=1) :
    6*(20*(d-1)*(2*d+1)+10*d)+sumT (refund L) ≤
      6*(10*(d+2)*C L 2 + 24*C L 3) := by
  obtain ⟨s,y,r⟩ := star h a b
  obtain ⟨o,H⟩ := getHub h a b y r
  obtain ⟨f,F⟩ := routing H
  have := parity_room hd ev H F c
  have := sharpen (by omega) H F
  omega

end Ternary.Bushlark
