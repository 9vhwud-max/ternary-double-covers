import Ternary.BuntingbirdMass

/-! A direction from which the other two compete for two letters. -/
namespace Ternary.Buntingbird
open Lower Chart
set_option maxHeartbeats 5600000
set_option maxRecDepth 5606

open Meadowlark Copperbird
open Joint hiding row
variable {d : Nat} {A L : List (Box d)} {B : List (Box (d+1))}
open Xenicus
open Sapayoa
open Brushtail
open Redpollfinch

theorem orientation {L : List (Box 3)} (h : StarLit L) (m : L.length=11)
    (a : 0<C L 0) (t : 2≤C L 3) :
    ∃ i j k : Fin 3, i≠j ∧ i≠k ∧ j≠k ∧ Xi L i≤1 ∧
      18≤width L k ∧ 17≤width L j ∧ (18≤width L j ∨ (Xi L i=0 ∧ 0<Xi L k)) := by
  obtain ⟨u,v,r,s⟩ := middle_mass h m a t
  have f := sum_Xi L
  by_cases q : ∀ i, 18≤width L i
  · have y : ∃ i, Xi L i≤1 := by
      apply Classical.byContradiction
      intro g
      have l : ∀ i, 2≤Xi L i := by
        intro i
        have : ¬Xi L i≤1 := fun e => g ⟨i,e⟩
        omega
      have b := sumI_mono l
      rw [uniform_sum] at b
      omega
    obtain ⟨i,z⟩ := y
    obtain ⟨j,k,ij,ik,jk⟩ := companions i
    exact ⟨i,j,k,ij,ik,jk,z,q k,Nat.le_trans (by decide) (q j),Or.inl (q j)⟩
  obtain ⟨x,g⟩ := Classical.not_forall.mp q
  have w (i) := wide h (by omega : 0<C L 3) i
  have xw := w x
  have z := thin_pair h m (i:=x) (by omega)
  have kpos : ∃ k, 0<Xi L k := by
    apply Classical.byContradiction
    intro g
    have e : Xi L=fun _ => 0 := by
      funext i
      exact Nat.eq_zero_of_not_pos (fun b => g ⟨i,b⟩)
    rw [e,sumI_zero] at f
    omega
  obtain ⟨k,p⟩ := kpos
  have kw := w k
  have big : 18≤width L k := by
    by_cases e : width L k=17
    · have := thin_pair h m e
      omega
    omega
  obtain ⟨i,j,ki,kj,ij⟩ := companions k
  have iw := w i
  have jw := w j
  rw [triple _ ki kj ij] at s
  have l := thin_pair h m (i:=i) (by omega)
  exact ⟨i,j,k,ij,ki.symm,kj.symm,by omega,big,jw,Or.inr ⟨by omega,p⟩⟩

end Ternary.Buntingbird
