import Ternary.FernbirdWitness

/-! Three strict letter sections at the first loss of a depleted star. -/
namespace Ternary.Fernbird
open Lower Chart
set_option maxHeartbeats 2880000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
open Treecreeper
variable {X : Path (Fin d)} {j : Fin (d+1)} {u : Cut}
open Broadbill CometInd
variable {x : Window d}
/-- Even before fixing any of the assigned entries, every
test with an outside star passes. -/
def Safe (A M : List (Box d)) (X : Path (Fin d)) :=
  ∀ w, External X w → Paid A M w

theorem safe_cut (r : Sealed L ((j,u)::relabel (old j) X))
    (g : Safe L U ((j,u)::relabel (old j) X)) :
    Safe (takeCut L j u) (takeCut U j u) X := by
  rintro w ⟨k,f,y⟩
  have a := g _ ⟨old j k,lift_free f j u,(old_window w j u k).trans y⟩
  cases u with
  | some v => exact pay_fixed L U j v w a
  | none =>
    apply Classical.byContradiction
    intro b
    exact first_closed r k f ((loss r.even j w a b).2 k y)

theorem three_prices (t : Valid X)
    (r : Sealed L ((j,none)::relabel (old j) X))
    (s : Safe L U ((j,none)::relabel (old j) X))
    (g : Matched L U ((j,none)::relabel (old j) X))
    (a : mass id (singles L j) X=0)
    (z : ¬Matched (singles L j) (singles U j) X) (v : Fin 3) :
    2^(d-X.length)+1 ≤
      mass id (restrictList L j v) X + mass id (restrictList U j v) X := by
  have y : Sealed L ((j,some v)::relabel (old j) X) := ⟨r.even,r.closed,r.plan⟩
  have q : Safe L U ((j,some v)::relabel (old j) X) := s
  have e := safe_cut y q
  exact (funded t (Broadbill.drop y) (fun w _ => e w)).2 ⟨_,transport r g a z v⟩

end Ternary.Fernbird
