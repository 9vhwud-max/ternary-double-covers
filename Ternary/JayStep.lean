import Ternary.JayCredit

/-! Test all nonpoint windows and keep a unit of surplus. -/
namespace Ternary.Jay
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem tests (d : Nat) : Test d := by
  induction d with
  | zero => exact first_credit
  | succ d ih =>
    intro L U p q h
    let i : Fin (d+1) := 0
    by_cases t : Tri L i
    · have g := credit_step ih p q h (i:=i) (by decide : 1≤1)
        (Hoopoe.single p (fun x _ => each h i x) (fun _ e => q _ (joint_solo e)))
      have := reach_tri t
      have : live L≤1 := by unfold live;split <;> decide
      omega
    have g := credit_step ih p q h (by decide : 0≤1) (fresh p (each h i) t)
    have := reach_base L i
    omega

theorem firm (p : FlareCut.Balanced A) (q : Pairs A)
    (h : CheckAt A M 1) (s : A≠[]) :
    2^d+1≤A.length+M.length := by
  have g := tests _ _ _ p q h
  simp [live,s] at g
  omega

theorem single_live (m : Solo L i) : singles L i≠[] := by
  obtain ⟨b,hb,a,e⟩ := m
  exact List.ne_nil_of_mem (free_mem hb e)

end Ternary.Jay
