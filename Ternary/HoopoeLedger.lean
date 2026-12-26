import Ternary.HoopoeFree

/-! Four children, with a bonus when all colours and a singleton occur. -/
namespace Ternary.Hoopoe
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}

variable {i : Fin (d+1)}

def reach (L : List (Box (d+1))) (i : Fin (d+1)) :=
  live (singles L i)+sum3 (fun v => live (restrictList L i v))

theorem reach_base (L : List (Box (d+1))) (i : Fin (d+1)) :
    2*live L ≤ reach L i := by
  have h := NovaCover.lengths L i
  have t (v) : (restrictList L i v).length ≤ L.length := Peak.capFace _ _ _
  have hs : (singles L i).length ≤ L.length := by
    rw [LimeProfile.singles];exact Peak.capAxis L i
  have := t 0;have := t 1;have := t 2
  simp only [sum3] at h
  simp only [reach,sum3,live]
  repeat' first | omega | split

theorem reach_tri (t : Tri L i) :
    3+live (singles L i) ≤ reach L i := by
  have a (v : Fin 3) : 0 < (hue L i v).length := (LimeProfile.general i t).1 v
  obtain ⟨v,_,b⟩ := Quartz.minimum L i
  have hs (j) : live (restrictList L i j) = 1 := by
    have k : 2*(hue L i v).length ≤ (restrictList L i j).length := (b j).1
    have := a v
    unfold live;split <;> omega
  simp only [reach,sum3,hs]
  omega

theorem reach_all (t : Tri L i) (s : Solo L i) :
    4 ≤ reach L i := by
  have hn : total L (HaloAxis.flag i) ≠ 0 := by
    intro h
    obtain ⟨a,ha,u,g⟩ := s
    obtain ⟨v,e⟩ := Mint.pairs h a ha
    rw [g] at e;contradiction
  have a := reach_tri t
  rw [live,LimeProfile.singles,ite_eq_right hn] at a
  omega

theorem ledger (i : Fin (d+1)) {e w : Nat}
    (v : ∀ j, Enough (restrictList L i j) (restrictList U i j) e)
    (z : Enough (singles L i) (singles U i) w) :
    2*2^(d+1)+reach L i ≤ 2*(L.length+U.length)+3*e+w := by
  have x := NovaCover.lengths L i
  have y := NovaCover.lengths U i
  have := v 0;have := v 1;have := v 2
  simp only [sum3,Enough,reach,Nat.pow_succ] at *
  omega

theorem settle (i : Fin (d+1)) {e w r : Nat}
    (v : ∀ j, Enough (restrictList L i j) (restrictList U i j) e)
    (z : Enough (singles L i) (singles U i) w)
    (fee : 2*live L+3*e+w ≤ reach L i+2*r+1) : Enough L U r := by
  have := ledger i v z
  unfold Enough
  omega

end Ternary.Hoopoe
