import Ternary.WattlebirdConcentration

/-! A large projection forces a dimension-independent extra charge. -/
namespace Ternary.Wattlebird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Wagtail Ibis

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {f : Fin d → Fin d}

theorem rate_pair (L : List (Box d)) (D : Distinct i j k)
    (p : Xij L j k=4) : 8≤Six (Wagtail.reserve L) i j k := by
  have u : Wagtail.reserve L j k i=4 := by
    simp [Wagtail.reserve,D.1,D.2.1,Wagtail.slice,p,rate]
  have v := reserve_rev L k j i
  unfold Six; omega

theorem arm3 (L : List (Box d)) (D : Distinct i j k)
    (p : Xij L j k=3) : 4≤Six (Wagtail.reserve L) i j k := by
  by_cases r : Xij L j i=4
  · have u : Wagtail.reserve L j i k=4 := by
      simp [Wagtail.reserve,D.2.1.symm,D.2.2.symm,Wagtail.slice,r,rate]
    unfold Six; omega
  by_cases t : Xij L k i=4
  · have u : Wagtail.reserve L k i j=4 := by
      simp [Wagtail.reserve,D.1.symm,D.2.2,Wagtail.slice,t,rate]
    unfold Six; omega
  have u : Wagtail.reserve L j k i=2 := by
    simp [Wagtail.reserve,D.1,D.2.1,Wagtail.slice,p,rate,r,t]
  have v := reserve_rev L k j i
  unfold Six; omega

theorem high_front (D : Distinct i j k) (p : Xij L j k≤4)
    (y : 12≤Xij L j k+Sora.count L i j k) : 6*112≤sumT (refund L) := by
  have q := concentrate L D
  have u : size3 L i j k=Sora.count L i j k := ite_eq_left D
  unfold over at q
  by_cases t : Xij L j k=4
  · have := rate_pair L D t
    omega
  by_cases v : Xij L j k=3
  · have := arm3 L D v
    omega
  omega

/-- A single heavy projected pair suffices; the dimension is unrestricted. -/
theorem marked_even (hd : 4≤d) (ev : d%2=0) (h : Double L)
    (a : C L 0=0) (b : C L 1=3) (c : C L 2+1=2*d)
    (D : Distinct i j k) (p : Xij L j k≤4)
    (y : 12≤Xij L j k+Sora.count L i j k) :
    5*d*(d-2)+28≤6*C L 3 := by
  have q := even hd ev h a b c
  have t : 20*d*(d-2)=4*(5*d*(d-2)) := by grind
  have := high_front D p y
  omega

end Ternary.Wattlebird
