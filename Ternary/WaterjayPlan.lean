import Ternary.WaterjayAxes

/-! Choose the absent tags and pass all later constraints to the tails. -/
namespace Ternary.Waterjay
open Cycle Lift
set_option maxHeartbeats 6990000
set_option maxRecDepth 6996

open Rustywing (Hue)
open Amberwing Dawnfinch Emberjay
variable {d k : Nat}
open Treejay
open Nightsun
open Firelark
open Nightjay
open Thistlejay
open Archwing

theorem choose_head (P : Family (d+1)) :
    ∃ a : Flag, (∀ b, P b → Dawnfinch.valid a b.1) ∧ (a=none → Full P 0) := by
  by_cases f : Full P 0
  · exact ⟨none,(fun _ _ h => by cases h),fun _ => f⟩
  obtain ⟨m,v⟩ := Classical.not_forall.mp f
  refine ⟨some m,?_,by simp⟩
  intro b t e
  exact v ⟨b,t,by rw [first]; exact (Option.some.inj e).symm⟩

theorem choose_chart (P : Family d) : ∃ A : Chart d, Fits A P := by
  induction d with
  | zero => exact ⟨(),fun i => Fin.elim0 i⟩
  | succ d ih =>
    obtain ⟨A,k⟩ := ih (tails P)
    obtain ⟨a,m,n⟩ := choose_head P
    refine ⟨(a,A),?_⟩
    intro i
    cases i using Fin.cases with
    | zero =>
      simp only [first]
      exact ⟨m,n⟩
    | succ j =>
      simp only [next]
      refine ⟨?_,fun h => (full_tail _ _).mp ((k j).2 h)⟩
      rintro ⟨s,b⟩ t
      exact (k j).1 b ⟨s,t⟩

def MatrixAt (P : Family d) (i j : Fin d) :=
  ∃ Q : Hue → Hue → Int, Centered Q ∧
    ∀ b, P b → dot (Q (tag (coord b i))) (coord b j)=sign (coord b j)

def Local (P : Family d) :=
  ∀ i j, i<j → Full P i → Full P j → MatrixAt P i j

theorem local_tail {P : Family (d+1)} (h : Local P) : Local (tails P) := by
  intro i j t m n
  obtain ⟨Q,p,r⟩ := h i.succ j.succ (Fin.succ_lt_succ_iff.mpr t)
    ((full_tail _ _).mp m) ((full_tail _ _).mp n)
  refine ⟨Q,p,?_⟩
  rintro b ⟨s,v⟩
  have a := r (s,b) v
  exact a

end Ternary.Waterjay
