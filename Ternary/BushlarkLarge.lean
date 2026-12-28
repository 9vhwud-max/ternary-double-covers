import Ternary.BushlarkParity

/-! Removing the bound on the parent pair multiplicity. -/
namespace Ternary.Bushlark
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Wagtail Ibis Wattlebird

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {f : Fin d → Fin d}

theorem multiple_room (hd : 6≤d) (ev : d%2=0) (H : Hub L s o) (F : Routing L s f)
    (kl : k≠l) :
    2*(4*Xij L k l + (d-2)*(Xij L k l%2)) ≤ plane (room L s f)+24 := by
  have w := raw L s f (by omega) k l
  have g := blank_cost L s k l
  obtain ⟨i,j,p,q⟩ := odd_route (by omega) F
  have ij := (F.aim p).ne
  have v : votes s f i j=1 := by rw [votes,p,q]
  by_cases t : Apart i j k l
  · have := cost4 hd H F i j (.inr (.inr v))
    have := two_edges L s f ij kl t
    have := vote_price H F k l
    omega
  have e : votes s f k l=1 := by
    have r := vote_rev s f k l
    unfold Apart at t
    grind
  have := room_double L s f kl
  omega

theorem rate_large (L : List (Box d)) (D : Distinct i j k)
    (a : 5≤Xij L j k) : 4*(Xij L j k/2)≤Six (Wagtail.reserve L) i j k := by
  have u : Wagtail.reserve L j k i=2*(Xij L j k/2) := by
    simp [Wagtail.reserve,D.1,D.2.1,Wagtail.slice,show Xij L j k≠3 by omega,rate]
  have v := reserve_rev L k j i
  unfold Six; omega

theorem high_multiple (H : Hub L s o) (F : Routing L s f)
    (hd : 6≤d) (ev : d%2=0) (D : Distinct i j k)
    (a : 5≤Xij L j k) (b : 12≤Xij L j k+Sora.count L i j k) :
    6*204≤30*plane (room L s f)+sumT (refund L) := by
  have h := multiple_room hd ev H F D.2.2
  have g := concentrate L D
  have u : size3 L i j k=Sora.count L i j k := ite_eq_left D
  have y := rate_large L D a
  have z := Nat.mul_le_mul_right (Xij L j k%2) (show 4≤d-2 by omega)
  unfold over at g
  by_cases r : Xij L j k=5
  · rw [r, show 5%2=1 by decide,Nat.mul_one] at h
    rw [r] at y; omega
  omega

theorem single (hd : 6≤d) (ev : d%2=0) (h : Double L)
    (a : C L 0=0) (b : C L 1=3) (c : C L 2%2=1)
    (D : Distinct i j k) (y : 12≤Xij L j k+Sora.count L i j k) :
    20*(d-1)*(2*d+1)+172 ≤ 10*(d+2)*C L 2 + 24*C L 3 := by
  obtain ⟨s,y₀,r⟩ := star h a b
  obtain ⟨o,H⟩ := getHub h a b y₀ r
  obtain ⟨f,F⟩ := routing H
  have := sharpen (by omega) H F
  by_cases p : 5≤Xij L j k
  · have := high_multiple H F hd ev D p y
    omega
  have := high_front D (by omega) y
  have := parity_room hd ev H F c
  omega

end Ternary.Bushlark
