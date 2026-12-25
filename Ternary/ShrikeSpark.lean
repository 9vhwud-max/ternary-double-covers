import Ternary.ShrikeSignal
import Ternary.ShrikeVertical

/-! Two children at most can use a ticket for each transverse axis. -/
namespace Ternary.Shrike
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)} {b : Box d} {c : Window d}
private noncomputable def payAt (L : List (Box d)) (i j : Fin d) (c : Window d) :=
  (used L c i * good L c j)*near L (put c i none) j

private noncomputable def tagFee (L : List (Box d)) (i : Fin d) (c : Window d) :=
  sumI (fun j => payAt L i j c)

private theorem two (h : Double L) (i j : Fin d) (c : Window d) (hs : axis c i = none) :
    sum3 (fun x => payAt L i j (child c i x)) ≤ ticket L c i * (2*near L c j) := by
  simp only [payAt,sum3,used,undo_child c i _ hs,child_good L c i hs]
  by_cases he : i=j
  · subst j; simp [near,hs]
  by_cases hz : units L c=[]
  · have hg (v : Fin 3) : good L (child c i v) j ≤ live L (child c i v) j :=
      Nat.le.intro (live_sum L (child c i v) j).symm
    have ht := transverse h c i j he hs hz
    have hq : good L (child c i 0) j + good L (child c i 1) j + good L (child c i 2) j ≤ 2 := by
      have := hg 0; have := hg 1; have := hg 2
      have := live_bit L (child c i 0) j
      have := live_bit L (child c i 1) j
      have := live_bit L (child c i 2) j
      omega
    have := Nat.mul_le_mul_left (ticket L c i * near L c j) hq
    simp only [hz,List.length_nil,ite_true]
    split <;> grind
  · have hn : (units L c).length ≠ 0 := fun e => hz (List.length_eq_zero_iff.mp e)
    simp [hn]

private theorem outlet (h : Double L) (i : Fin d) (c : Window d) (hs : axis c i = none) :
    sum3 (fun x => tagFee L i (child c i x)) ≤ ticket L c i * (2*border L c) := by
  have hu := sumI_mono (fun j => two h i j c hs)
  simp only [sum3,sumI_add,sumI_mul] at hu
  exact hu

theorem spent (h : Double L) (c : Window d) :
    total (units L c) (fun b => spark L b c) = sumI (fun i => tagFee L i c) := by
  unfold spark tagFee payAt
  simp only [← sumI_swap,signal_sum h]

theorem spark_total (P Q : Nat) (h : Double L) :
    P*census P Q (fun c => total (units L c) (fun b => spark L b c)) ≤
      Q*(4*d*census P Q (fun c => (units L c).length)) := by
  simp only [spent h]
  have hb (i : Fin d) : P*census P Q (tagFee L i) ≤
      Q*census P Q (fun c => ticket L c i * (2*border L c)) := by
    have hid : tagFee L i = fun c => if axis c i = none then 0 else tagFee L i c := by
      funext c
      split
      · next e => simp [tagFee,payAt,used,good,e,sumI_zero]
      · rfl
    conv => lhs; rw [hid,←transport]
    apply Nat.mul_le_mul_left
    apply census_mono
    intro c
    split
    · exact outlet h _ _ (by assumption)
    · exact Nat.zero_le _
  have hu := sumI_mono hb
  rw [sumI_mul,sumI_mul,←census_sumI P Q (tagFee L),
      ←census_sumI P Q (fun i c => ticket L c i * (2*border L c))] at hu
  simp only [sumI_end] at hu
  have hx := census_mono P Q (fun c =>
    Nat.mul_le_mul_right (2*border L c) (ticket_mass L c))
  rw [show (fun c => 1*(2*border L c)) = fun c => 2*border L c by
    funext c; rw [Nat.one_mul],census_mul] at hx
  have := border_charge P Q L
  exact Nat.le_trans hu (Nat.mul_le_mul_left _ (Nat.le_trans hx (by grind)))

end Ternary.Shrike
