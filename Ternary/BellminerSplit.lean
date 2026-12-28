import Ternary.BellminerCharge

/-! Separate low and high reserves before combining disjoint charges. -/
namespace Ternary.Bellminer
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Wagtail Ibis Wattlebird Bushlark

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {f : Fin d → Fin d}

/-- Split by the sum of the three reserves, not by a choice of order. -/
noncomputable def part (L : List (Box d)) (s : Fin d) (o : Fin d → Z)
    (b : Bool) (i j k : Fin d) :=
  if decide (12≤Six (Wagtail.reserve L) i j k)=b then rebate L s o i j k else 0

theorem split_sum (L : List (Box d)) (s : Fin d) (o : Fin d → Z) :
    sumT (part L s o true)+sumT (part L s o false)=sumT (rebate L s o) := by
  rw [←Myrtle.addT]
  have p (i j k) : part L s o true i j k + part L s o false i j k = rebate L s o i j k := by
    unfold part; split <;> simp_all
  exact congrArg sumT (funext fun i => funext fun j => funext (p i j))

theorem part6 (L : List (Box d)) (s : Fin d) (o : Fin d → Z)
    (D : Distinct i j k) (b : Bool) :
    6*part L s o b i j k≤sumT (part L s o b) := by
  have u (a c e : Fin d) : part L s o b a c e=part L s o b c a e := by
    rw [part,part,six12 _ a c,rebate12 L s o a c]
  have v (a c e : Fin d) : part L s o b a c e=part L s o b a e c := by
    rw [part,part,six23 _ a c,rebate23 L s o a c]
  have g := six_below D (part L s o b)
  have := u j i k; have := v i k j; have := u k i j
  have := v j k i; have := v k j i
  unfold Six at g
  omega

theorem spent (hd : 6≤d) (ev : d%2=0) (H : Hub L s o) (F : Routing L s f)
    (c : 2*d+3≤C L 2) (e : C L 2%2=1) :
    6*80≤30*plane (room L s f)+sumT (part L s o true) := by
  by_cases y : 16≤plane (room L s f)
  · omega
  obtain ⟨i,j,k,D,u,v⟩ := crossing24 hd ev H F c (by omega)
  obtain ⟨p,q⟩ := cost24 H D u v
  have t := part6 L s o D true
  rw [part,ite_eq_left (by simp [p])] at t
  have := parity_room hd ev H F e
  omega

end Ternary.Bellminer
