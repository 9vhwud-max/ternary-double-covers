import Ternary.TreecreeperVein

/-! Pay two distinct letter children in every protected cut. -/
namespace Ternary.Treecreeper
open Lower Chart
set_option maxHeartbeats 2860000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
def Firm (d : Nat) :=
  ∀ L U V : List (Box d), FlareCut.Balanced L → Series L → CheckAt L U 1 →
    Vein L V → 2^d+1≤L.length+U.length

def bill (k a : Nat) := if a=1 then 2 else k

theorem bills (a b c k : Nat) (h : a%2+b%2+c%2=2) (_w : k≤1) :
    4+k≤bill k (a%2)+bill k (b%2)+bill k (c%2) := by
  unfold bill;split <;> split <;> split <;> omega

theorem letter_bill (ih : Firm d) (p : FlareCut.Balanced L) (s : Series L)
    (h : CheckAt L U 1) (r : Vein L V) (i : Fin (d+1)) (x : Window d)
    {k : Nat} (w : k≤1) (t : k=1 → Tri L i) (v : Fin 3) :
    2^d+bill k (Active.count (restrictList V i v) x%2) ≤
      (restrictList L i v).length+(restrictList U i v).length+1 := by
  unfold bill
  split
  · rename_i m
    have := ih _ _ _ (LimeProfile.fixed p i v) (descend_series (child_fixed L i v) s)
      (fixed_check h i v) (follows r i v x m)
    omega
  have y := letter_children (stages d) p s (by decide) h i v
  unfold Enough live at y
  by_cases e : k=1
  · have := fixed_positive (t e) v
    split at y <;> omega
  omega

theorem combine (ih : Firm d) (p : FlareCut.Balanced L) (s : Series L)
    (h : CheckAt L U 1) (r : Vein L V) (i : Fin (d+1))
    {k : Nat} (w : k≤1) (t : k=1 → Tri L i)
    (f : 2^d+1≤(singles L i).length+(singles U i).length+2*k) :
    2^(d+1)+1≤L.length+U.length := by
  obtain ⟨x,m⟩ := pair_line r i
  let g := letter_bill ih p s h r i x w t
  have := g 0;have := g 1;have := g 2
  have := bills _ _ _ k m w
  have := NovaCover.lengths L i
  have := NovaCover.lengths U i
  simp only [sum3,Nat.pow_succ] at *
  omega

end Ternary.Treecreeper
