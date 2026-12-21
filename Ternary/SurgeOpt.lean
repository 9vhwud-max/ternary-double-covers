import Ternary.SurgeStar
import Ternary.SurgeCount

namespace Ternary.Surge
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open Purse OuterPay Active.Refine.Foot
open scoped Classical
set_option maxHeartbeats 4000000

variable {L : List (Box 6)} {g : Fin 6 → Window 6 → Nat}

theorem headOnly (v : Visible L) (h : Double L) (w : Five L) :
    census 1 1 (Prism.source L 0) = 18 := by
  have a (j : Fin 3) (x : Window 5) : Prism.source L 0 (some j,x) = 0 :=
    ite_eq_right (fun p => Option.some_ne_none j p.1)
  rw [census]
  simp only [a,test v h w,Nat.one_mul,Nat.add_zero]
  exact eighteen

theorem profile (v : Visible L) (h : Double L)
    (ok : ∀ i x, g i x ≤ Prism.source L i x) :
    Prism.chosen g = census 1 1 (g 0) ∧
    census 1 1 (Prism.seen g) = 3*Prism.chosen g := by
  have s (i : Fin 5) (x) : g i.succ x = 0 :=
    Nat.eq_zero_of_le_zero (Nat.le_trans (ok _ _) (Nat.le_of_eq (silent v h i x)))
  have t : Prism.chosen g = census 1 1 (g 0) := by
    rw [Prism.chosen,sumI]
    simp only [show ∀ i : Fin 5, g i.succ = fun _ => 0 from fun i => funext (s i),
      census_const,Nat.zero_mul,sumI_zero,Nat.add_zero]
  refine ⟨t,?_⟩
  have a (i : Fin 5) (x) : Prism.ask g i.succ x = 0 := by simp [Prism.ask,s]
  have b (x) : g 0 x ≤ 1 := by
    apply Nat.le_trans (ok 0 x);unfold Prism.source;split <;> decide
  have c (x) : Prism.seen g x = Prism.ask g 0 x := by
    have l : Prism.ask g 0 x ≤ 1 := by unfold Prism.ask;split;decide;apply b
    rw [Prism.seen,sumI]
    simp only [a,sumI_zero,Nat.add_zero]
    split <;> omega
  have z (j : Fin 3) (x : Window 5) : g 0 (some j,x) = 0 := by
    apply Nat.eq_zero_of_le_zero
    exact Nat.le_trans (ok _ _) (Nat.le_of_eq (ite_eq_right (fun p => Option.some_ne_none j p.1)))
  rw [t,funext c]
  conv => lhs; rw [census]
  conv => rhs; rw [census]
  have d (j : Fin 3) (x : Window 5) : Prism.ask g 0 (some j,x) = g 0 (none,x) := rfl
  have e (x : Window 5) : Prism.ask g 0 (none,x) = 0 := rfl
  simp only [d,e,z,
    Nat.one_mul,Nat.zero_add,Nat.add_zero,census_add]
  omega

theorem optimum (v : Visible L) (h : Double L) (w : Five L) :
    Prism.chosen (Prism.source L) = 18 ∧
    census 1 1 (Prism.seen (Prism.source L)) = 54 ∧
    ∀ f, (∀ i x, f i x ≤ Prism.source L i x) →
      Prism.chosen f ≤ 18 ∧ census 1 1 (Prism.seen f) = 3*Prism.chosen f ∧
      35*census 1 1 (Prism.seen f) < 2*4^6 + 35*Prism.chosen f := by
  have := headOnly v h w
  obtain ⟨a,b⟩ := profile (g:=Prism.source L) v h (fun _ _ => Nat.le_refl _)
  refine ⟨by omega,by omega,?_⟩
  intro f ok
  have := census_mono 1 1 (ok 0)
  have := profile v h ok
  omega

theorem obstruction :
    Double Mixed.realCover ∧ Five Mixed.realCover ∧ Mixed.realCover.length = 183 ∧
    (∃ K a i, Island Mixed.realCover K a i ∧ sumI (component Mixed.realCover i) = 5 ∧
      Deficient Mixed.realCover K) ∧
    ∀ f, (∀ i x, f i x ≤ Prism.source Mixed.realCover i x) →
      35*census 1 1 (Prism.seen f) < 2*4^6 + 35*Prism.chosen f := by
  obtain ⟨K,a,i,S,_,five,d,_⟩ := Mixed.realIsland
  exact ⟨Mixed.realDouble,Mixed.realFive,Mixed.realSize,⟨K,a,i,S,five,d⟩,
    fun f ok => ((optimum visibleReal Mixed.realDouble Mixed.realFive).2.2 f ok).2.2⟩

end Ternary.Surge
