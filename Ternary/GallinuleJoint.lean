import Ternary.GallinulePlane

namespace Ternary.Gallinule
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
open Plover Heron Pine Auk
variable {i j k : Fin d} {x y z : Ink}
open Eider
open Flamingo

/-! Transferring all scores to the same actual window. -/

section
/-- Keep the surrounding window and both coordinates fixed while all scores
are evaluated on each of the nine positions. -/
def sheet (i j : Fin d) (f : Weight d) (v : Window d) : Map2 :=
  fun a b => f (child (child v j b) i a)

theorem sheet_area (i j : Fin d) (f : Weight d) (v : Window d) :
    area (sheet i j f v)=lineSum j (lineSum i f) v := area_v _

theorem sheet_load (ij : i≠j) (v : Window d) (L : List (Box d)) (a b : Ink) :
    loadAt L (child (child v j b) i a) i=vert (slab L v i j) b ∧
    loadAt L (child (child v j b) i a) j=horiz (slab L v i j) a := by
  constructor
  · rw [steady,vert_slab]
  rw [children ij.symm,steady,horiz_slab _ _ ij]

theorem sheet_rim (ij : i≠j) (v : Window d) (L : List (Box d)) :
    sheet i j (fun w => rim L w i*rim L w j) v=hollow (slab L v i j) := by
  funext a b
  have hw := sheet_load ij v L a b
  simp only [sheet,rim,hollow,hw.1,hw.2,←show slab L v i j a b=halfAt L (child (child v j b) i a) from rfl]
  (repeat split) <;> first | decide | grind

theorem sheet_arm (ij : i≠j) (v : Window d) (L : List (Box d)) :
    sheet i j (fun w => arm L w i*arm L w j) v=cross (slab L v i j) := by
  funext a b
  have hw := sheet_load ij v L a b
  simp only [sheet,Flamingo.arm,cross,hw.1,hw.2]
  (repeat split) <;> first | decide | grind

theorem sheet_bad (ij : i≠j) (v : Window d) (L : List (Box d)) :
    sheet i j (fun w => bad L w i j) v=debit (slab L v i j) := by
  funext a b
  have hw := sheet_load ij v L a b
  simp only [sheet,bad,ite_eq_right ij,unitCost,Swollen,debit,cross,hw.1,hw.2,
    size_other _ _ ij,size_step]
  unfold sizeAt
  (repeat split) <;> first | decide | grind

theorem storm_big (h : Double L) (v : Window d) :
    storm L v=big (halfAt L v) := by
  have := twice h v
  unfold storm big
  split <;> split <;> omega

def held (L : List (Box d)) (v : Window d) (i : Fin d) := storm L v*off L v i

theorem sheet_reserve (h : Cell L J v) (hi : i∈J) (hj : j∈J) (ij : i≠j) :
    sheet i j (fun w => held L w i) v=reserve (slab L v i j) := by
  funext a b
  have p := (h.move hj b).move hi a
  rw [sheet,held,storm_big h.exactCover,off,p.parity hi,(sheet_load ij _ _ a b).1]
  rfl

theorem sheet_back (ij : i≠j) (v : Window d) (f : Weight d) :
    area (sheet i j f v)=area (sheet j i f v) := by
  rw [←mirror_area (sheet i j f v)]
  apply congrArg area
  funext a b
  rw [mirror,sheet,sheet,children ij]

theorem sheet_price (h : Cell L J v) (hi : i∈J) (hj : j∈J) (ij : i≠j)
    (r : Nat) (hr : 2≤r) :
    4*area (sheet i j (fun w => rim L w i*rim L w j) v)+
      (r+1)*area (sheet i j (fun w => bad L w i j) v) ≤
      area (sheet i j (fun w => arm L w i*arm L w j) v)+
      2*r*(area (sheet i j (fun w => held L w i) v)+area (sheet i j (fun w => held L w j) v))+
      area (sheet i j (storm L) v) := by
  have t : sheet i j (storm L) v = fun a b => big (slab L v i j a b) :=
    funext fun _ => funext fun _ => storm_big h.exactCover _
  have m : slab L v j i=mirror (slab L v i j) := slab_symm L v ij.symm
  rw [sheet_rim ij,sheet_bad ij,sheet_arm ij,sheet_reserve h hi hj ij,sheet_back ij,
    sheet_reserve h hj hi ij.symm,m,t]
  exact planar (cell_frame h hi hj ij) r hr
end

/-! Both directions, including the diagonal, on an arbitrary clean field. -/

section
open Dotterel

def chip (L : List (Box d)) (w : Window d) (i j : Fin d) :=
  if j=i then rim L w i else 0

def account (L : List (Box d)) (J : List (Fin d)) (w : Window d) :=
  total J (held L w)

noncomputable def owed (L : List (Box d)) (r : Nat) (w : Window d) (i j : Fin d) :=
  4*(rim L w i*rim L w j)+(r+1)*bad L w i j

def budget (L : List (Box d)) (r : Nat) (w : Window d) (i j : Fin d) :=
  arm L w i*arm L w j+2*r*(held L w i+held L w j)+storm L w+4*chip L w i j

variable (P : Field L J)

theorem pair_bound (hi : i∈J) (hj : j∈J) (r : Nat) (hr : 2≤r) :
    P.sum (fun w => owed L r w i j)≤P.sum (fun w => budget L r w i j) := by
  by_cases ij : i=j
  · subst j
    apply P.le
    intro w _
    have b := Nat.mul_le_mul_left (rim L w i) (rim_bound L w i)
    simp only [owed,budget,chip,bad,ite_true,Nat.mul_zero,Nat.add_zero]
    omega
  have e := P.le fun v h => sheet_price h hi hj ij r hr
  simp only [sheet_area,P.add,P.mul,P.shift j hj,P.shift i hi] at e
  unfold owed budget
  simp only [P.add,P.mul]
  have payment (x y a b c d t : Nat)
      (q : 4*(3*(3*x))+(r+1)*(3*(3*y))≤3*(3*a)+
        2*r*(3*(3*b)+3*(3*c))+3*(3*d)) :
      4*x+(r+1)*y≤a+2*r*(b+c)+d+4*t := by grind
  exact payment _ _ _ _ _ _ _ e

theorem sum_owed (L : List (Box d)) (J : List (Fin d)) (r : Nat) (w : Window d) :
    total J (fun i => total J (owed L r w i)) =
      4*rims L J w^2+(r+1)*fees L J w := by
  unfold owed
  simp only [total_plus,total_scale,scale_back,fees,rims,Nat.pow_two]

theorem sum_chip (L : List (Box d)) (w : Window d) (hj : J.Nodup) :
    total J (fun i => total J (chip L w i))=rims L J w :=
  equal_on J fun _ hi => delta_list hj hi _

theorem sum_budget (L : List (Box d)) (r : Nat) (w : Window d) (hj : J.Nodup) :
    total J (fun i => total J (budget L r w i)) =
      rays L J w^2+4*r*J.length*account L J w+J.length^2*storm L w+4*rims L J w := by
  unfold budget
  simp only [total_plus,total_const,total_scale,scale_back,
    sum_chip L w hj,rays,account]
  grind

/-- Joint pricing on a clean grid. The same heavy point need not be
paid twice for simultaneous vacancies and swollen crossings. -/
theorem joint (r : Nat) (hr : 2≤r) :
    4*P.sum (fun w => rims L J w^2)+(r+1)*P.sum (fees L J) ≤
    P.sum (fun w => rays L J w^2)+4*r*J.length*P.sum (account L J)+
      J.length^2*P.sum (storm L)+4*P.sum (rims L J) := by
  have bound : P.sum (fun w => total J (fun i => total J (owed L r w i))) ≤
      P.sum (fun w => total J (fun i => total J (budget L r w i))) := by
    simp only [P.swap]
    exact total_le J _ _ fun i hi => total_le J _ _ fun j hj => pair_bound P hi hj r hr
  simpa only [sum_owed,sum_budget L r _ P.nodup,P.add,P.mul] using bound
end

end Ternary.Gallinule
