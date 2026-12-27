import Ternary.NoddyRestore

/-! An eighth-unit potential gives a nonpoint bound with no dimension term. -/
namespace Ternary.Noddy
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay Kea Lyrebird Motmot Mynah
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


def Floor (A M : List (Box d)) := 8*2^d+chip A ≤ 8*(A.length+M.length+1)+fund A

theorem no_axis (p : FlareCut.Balanced A) (h : CheckAt A M 1) (q : Pairs A) :
    Floor A M := by
  have g := Jay.tests _ _ _ p q h
  rw [Floor,chip_pure q]
  omega

theorem step (p : FlareCut.Balanced L) (a : Safe L) (q : Apart L)
    (h : CheckAt L U 1) (m : Solo L i)
    (b : sumI (rateNet L i)≤10+2*stake (singlesAt L i))
    (g : ∀ v, Floor (restrictList L i v) (restrictList U i v)) : Floor L U := by
  have e := joint_ledger p a q m b
  have t := star_cost p q m h
  have := NovaCover.lengths L i
  have := NovaCover.lengths U i
  have := g 0;have := g 1;have := g 2
  simp only [letters,sum3,Floor,Nat.pow_succ] at *
  omega

theorem point_free (p : FlareCut.Balanced A) (a : Safe A) (q : Apart A)
    (h : CheckAt A M 1) : Floor A M := by
  induction d with
  | zero => exact no_axis p h (fun i => Fin.elim0 i)
  | succ d ih =>
    by_cases e : Pairs A
    · exact no_axis p h e
    obtain ⟨x,m,u⟩ := Noddy.choose p a e
    refine step p a q h m u (fun v => ?_)
    exact ih (LimeProfile.fixed p x v) (safe_letter a x v)
      (apart_child q (child_fixed A x v)) (fixed_check h x v)

end Ternary.Noddy
