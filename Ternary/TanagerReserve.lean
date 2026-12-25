import Ternary.TanagerHub

/-! A dimension-free bound for total degree above four. -/
namespace Ternary.Tanager
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Petrel
open Hazel (shout shout_cost shout_both sumCuts)
variable {d : Nat} {B : List (Box (d+1))} {s i j : Fin (d+1)}

theorem Hub.send (q : Hub B s) (i) :
    reserve B s i≤sumI (ship B s i) := by
  classical
  by_cases is' : i=s
  · simp [reserve,is']
  obtain ⟨j,_,u,a⟩ := target q.double q.empty q.hub q.off i is'
  refine Nat.le_trans ?_ (sumI_ge (ship B s i) j)
  by_cases js : j=s
  · rw [js] at u
    simp only [ship,is',js,ite_false,ite_true]
    unfold reserve; split <;> try omega
    split <;> omega
  obtain ⟨v,p⟩ := a js
  have z := sum3ge (sources B i) v
  rw [source_sum,q.empty,q.off i is'] at z
  have := Y_ne_one q.double q.empty i (q.off i is') j v
  have x : shout B i j := ⟨v,by omega,by omega⟩
  simp [ship,is',js,x]

def over (B : List (Box (d+1))) (s i : Fin (d+1)) :=
  if i=s then spoke B i else spoke B i-4

theorem Hub.total (q : Hub B s) :
    sumI (over B s)+6*d≤3*C B 2 := by
  have r := (fund B (reserve B s) (ship B s) q.send q.pair).1
  have e (i) : over B s i+6 =
      spoke B i+reserve B s i+6*(if i=s then 1 else 0) := by
    by_cases is' : i=s
    · simp [over,reserve,is']
    obtain ⟨j,_,v,_⟩ := target q.double q.empty q.hub q.off i is'
    have : Xij B i j≤spoke B i := sumI_ge _ _
    simp only [over,reserve,is',ite_false]
    split <;> omega
  have t := congrArg sumI (funext e)
  have w : sumI (spoke B)=2*C B 2 := sum_Xij B
  rw [sumI_add,Wagtail.p_one,sumI_add,sumI_add,sumI_mul,sumI_delta,w] at t
  omega

end Ternary.Tanager
