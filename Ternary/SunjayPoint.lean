import Ternary.SunjayTable

/-! Integrate the contribution of one binary word. -/
namespace Ternary.Sunjay
open Cycle Lift
set_option maxHeartbeats 7140000
set_option maxRecDepth 7146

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
open Fawnjay
open Rosejay
open Sandjay
open Kitejay

noncomputable def dotAt (y : Bits d) (x : Bits d) : Nat := by
  classical
  exact if x=y then 1 else 0

theorem lit (y : Bits d) : dotAt y y=1 := by
  classical
  simp [dotAt]

theorem dark {y x : Bits d} (n : x≠y) : dotAt y x=0 := by
  classical
  simp [dotAt,n]

theorem beam (y : Bits d) : area (dotAt y)=1 := by
  induction d with
  | zero =>
    rw [area]
    have v : (fun _ : Fin 0 => false)=y := funext fun i => Fin.elim0 i
    rw [v,lit]
  | succ d ih =>
    have a : (fun z => dotAt y (grow (y 0) z))=dotAt (cut y) := by
      funext z
      by_cases e : z=cut y
      · subst z; rw [restore,lit,lit]
      have v : grow (y 0) z≠y := by
        intro m
        apply e
        funext i
        exact (tail _ _ i).symm.trans (congrFun m i.succ)
      rw [dark v,dark e]
    have b : (fun z => dotAt y (grow (!y 0) z))=fun _ => 0 := by
      funext z
      apply dark
      intro m
      have t := congrFun m 0
      rw [start] at t
      cases y 0 <;> grind
    rw [area]
    cases v : y 0 <;> rw [v] at a b <;> simp only [Bool.not_false,Bool.not_true] at b
    · rw [a,b,ih,Marshjay.const,Nat.mul_zero]
    rw [b,a,ih,Marshjay.const,Nat.mul_zero,Nat.zero_add]

end Ternary.Sunjay
