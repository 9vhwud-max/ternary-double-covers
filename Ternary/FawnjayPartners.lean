import Ternary.FawnjayBijection

/-! Exact conservation forces four mixed differences of opposite sign. -/
namespace Ternary.Fawnjay
open Cycle Lift
set_option maxHeartbeats 7100000
set_option maxRecDepth 7106

open Rustywing (Hue)
open Marshjay
variable {d : Nat}
open Larkjay
open Fernjay
open Rainjay
open Reedjay
variable {k : Nat}
open Juniperjay
open Skyjay

theorem partners {W : Labels d} {g : Ledger d} {e : Colors d} {i j : Fin d}
    {t : Slot} (h : Covers W g k) (r : Sparse W e) (q : Interaction W g e t i j)
    (a b : Hue) (u : a≠W t i) (v : b≠W t j) :
    ∃ l : Slot, W l i=a ∧ W l j=b := by
  obtain ⟨_,m,n,x,p⟩ := q
  apply Classical.byContradiction
  intro l
  let y := paint (W t) x
  let f := fun z : Slot => contrast (W z) (g z) y i j (W t i) (W t j) a b
  have inv : signed f=0 := conserved W g h _ _ _ _ _ _ _
  have same : f=fun z => if z=t then f t else 0 := by
    funext z
    by_cases eq : z=t
    · rw [eq,ite_eq_left rfl]
    rw [ite_eq_right eq]
    exact cancel _ _ _ _ _ _ _ _ _ (Reedjay.unique r m eq) (Reedjay.unique r n eq)
      (fun s => l ⟨z,s⟩)
  have w : f t=0 := (at_one t (f t)).symm.trans ((congrArg signed same).symm.trans inv)
  apply p
  have z := (primary W g i j t y a b u v).symm.trans w
  simpa only [impact,y,observe_paint] using z

theorem linked {W : Labels d} {g : Ledger d} {e : Colors d} {i j : Fin d}
    {t : Slot} (h : Covers W g k) (r : Sparse W e) (q : Interaction W g e t i j)
    (x : Colors d) {u : Slot} (p : u≠t) :
    impact W g i j x t+impact W g i j x u=0 := by
  have m := q.2.1
  have n := q.2.2.1
  let f := fun z : Slot => contrast (W z) (g z) x i j (W t i) (W t j) (W u i) (W u j)
  have v : signed f=0 := conserved W g h _ _ _ _ _ _ _
  have a := Reedjay.unique r m p
  have b := Reedjay.unique r n p
  have left : f t=impact W g i j x t := primary _ _ _ _ _ _ _ _ a b
  have right : f u=impact W g i j x u := reverse _ _ _ _ _ _ _ _ _ rfl rfl a b
  have non (w : Slot) (l : w≠t) (s : w≠u) : f w=0 := by
    apply cancel _ _ _ _ _ _ _ _ _ (Reedjay.unique r m l) (Reedjay.unique r n l)
    intro jn
    exact s (unique_pair (fun z => W z i) (fun z => W z j) t
      (partners h r q) l p jn.1 jn.2)
  rw [two_values (Ne.symm p) _ non,left,right] at v
  exact v

end Ternary.Fawnjay
