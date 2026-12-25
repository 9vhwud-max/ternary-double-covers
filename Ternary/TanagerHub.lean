import Ternary.TanagerLimit

/-! Reserve a third pair on a noncentral axis of degree three. -/
namespace Ternary.Tanager
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Petrel
open Hazel (shout shout_cost shout_both sumCuts)
variable {d : Nat} {B : List (Box (d+1))} {s i j : Fin (d+1)}

structure Hub (B : List (Box (d+1))) (s : Fin (d+1)) : Prop where
  double : Double B
  empty : C B 0=0
  lines : C B 1=3
  hub : Xi B s=3
  off : ∀ i, i≠s → Xi B i=0

def reserve (B : List (Box (d+1))) (s i : Fin (d+1)) :=
  if i=s then 0 else if spoke B i=3 then 3 else 2

noncomputable def ship (B : List (Box (d+1))) (s i j : Fin (d+1)) := by
  classical
  exact if i=s then 0 else if j=s then Xij B i j else
    if shout B i j then reserve B s i else 0

theorem Hub.pair (q : Hub B s) (i j) :
    ship B s i j+ship B s j i≤Xij B i j := by
  classical
  by_cases is' : i=s
  · subst i
    by_cases js : j=s
    · simp [js,ship]
    simp [ship,js,Xij_symm B j s]
  by_cases js : j=s
  · simp [ship,is',js]
  simp only [ship,reserve,is',js,ite_false]
  by_cases x : shout B i j
  · by_cases y : shout B j i
    · have r := shout_both q.double (q.off _ is') (q.off _ js) x y
      have a : Xij B i j≤spoke B i := sumI_ge _ _
      have b : Xij B i j≤spoke B j := by rw [Xij_symm]; exact sumI_ge _ _
      rw [ite_eq_left x,ite_eq_left y]
      split <;> split <;> omega
    rw [ite_eq_left x,ite_eq_right y]
    have := shout_cost x (q.off _ js)
    split <;> omega
  by_cases y : shout B j i
  · rw [ite_eq_right x,ite_eq_left y,Xij_symm B i j]
    have := shout_cost y (q.off _ is')
    split <;> omega
  simp [x,y]

end Ternary.Tanager
