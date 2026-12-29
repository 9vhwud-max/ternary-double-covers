import Ternary.ParrotbillExit

/-! The two unprotected budgets at a pivot or a mixed axis missing one pair colour. -/
namespace Ternary.Monal
open Lower Chart
set_option maxHeartbeats 3020000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
open Parrotbill
variable {e : Nat} {i : Fin (d+1)}

theorem nonpoint (h : CheckAt A M e) : CheckAt A M 1 :=
  fun w t => h w (.inr (t.resolve_left (by decide)))

theorem pure (p : FlareCut.Balanced A) (q : ∀ i, ¬Solo A i) : Weka.Result A :=
  ⟨fun M => (Hoopoe.all_levels d).basic A M p (fun i a => (q i a).elim),
    fun _ _ h r => Treecreeper.pure_case p q h r⟩

theorem plain_open (s : Weka.Below L) (w : e≤1) (h : CheckAt L U e) (i : Fin (d+1)) (v : Fin 3) :
    Enough (restrictList L i v) (restrictList U i v) e :=
  (Weka.fixed s i v).plain _ _ w (fixed_check h i v)

theorem plain_missing (s : Weka.Below L) (p : FlareCut.Balanced L)
    (w : e≤1) (h : CheckAt L U e) (n : ¬Tri L i) : Enough L U e := by
  have y := (Weka.star s i).plain _ 0 (by decide) (fresh p (each h i) n)
  apply settle i (plain_open s w h i) y
  have := reach_base L i;omega

theorem plain_active (s : Weka.Below L) (w : e≤1) (h : CheckAt L U e)
    (q : Solo L i) (t : Tri L i)
    (z : 2^d≤(singles L i).length+(singles U i).length+1) : Enough L U e := by
  have b : Enough (singles L i) (singles U i) 2 := by
    have : live (singles L i)≤1 := by unfold live;split <;> decide
    unfold Enough;omega
  apply settle i (plain_open s w h i) b
  have := reach_all t q
  have : live L≤1 := by unfold live;split <;> decide
  omega

end Ternary.Monal
