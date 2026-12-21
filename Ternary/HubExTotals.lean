import Ternary.HubExGold

namespace Ternary.Active.Refine.Foot.Offset.HubEx
open Chart Lower Corner Cascade RG SupportCode OuterPay Cycle Front
attribute [local instance] Mixed.eachCut
variable {i j : Fin 5} {x : Window 5}

open scoped Classical

theorem excess : subtotal K (over L) = 360 := by
  have eq (x : Window 5) : K x * over L x = K x * excessBit x := by
    by_cases k : K x = 0
    · simp [k]
    simp only [over,excessBit,mass x k,degreeAt,(redValue x).1,(redValue x).2]
  unfold subtotal
  rw [funext eq]
  exact rawTotal

theorem nearEq (x : Window 5) : near L x = nearBit x := by
  unfold near nearBit
  by_cases b : ∃ i, OnWeak L i x
  · rw [ite_eq_left b]
    obtain ⟨i,w⟩ := b
    have t := sumI_ge (fun j => weakBit j x) i
    have := (weakIff i x).mp w
    rw [ite_eq_right (by omega)]
  have zero (i : Fin 5) : weakBit i x = 0 := by
    have t : weakBit i x ≤ 1 := (lines i x).2.2.1
    have n : weakBit i x ≠ 1 := fun e => b ⟨i,(weakIff i x).mpr e⟩
    omega
  simp [b,zero,sumI_zero]

theorem incidence : subtotal K (near L) = 250 := by
  rw [funext nearEq]
  exact nearTotal

noncomputable def high (x : Window 5) :=
  if count L x = 0 ∧ ∃ i, serves L i x ∧ 48 ≤ allAt i (Front.quoteAt L) x then 1 else 0

theorem high_count : 40 ≤ subtotal K high := by
  rw [←highTotal]
  apply census_mono
  intro x
  apply Nat.mul_le_mul_left
  by_cases e : heavyBit x = 0
  · rw [e]; exact Nat.zero_le _
  obtain ⟨z,f,y,o⟩ := highTest x e
  have k : K x ≠ 0 := by rw [(cell _ _ f).1]; decide
  rw [o]; unfold high
  exact Nat.le_of_eq (ite_eq_left ⟨(mass x k).trans z,which x,live f,
    by rw [quotes f]; exact y⟩).symm

theorem hub : Hub L center ∧ over L center = 24 := by
  have k : K center ≠ 0 := by decide +kernel
  simp only [Hub,over,mass _ k,degreeAt,(redValue center).1,(redValue center).2]
  decide +kernel

theorem full : sumI (component L 0) = 5 := by
  have r := (purity (allGold 0).1).1
  have := competitors _ r.1
  have := r.2.2.2.1
  have := cap 0
  omega

theorem counter :
    Double L ∧ Five L ∧ L.length = 56 ∧ Island L K (put center 0 none) 0 ∧
    sumI (component L 0) = 5 ∧ census 1 1 K = 310 ∧
    subtotal K (count L) = 320 ∧ K center = 1 ∧ Hub L center ∧
    (∀ i, Red L i center ∧ pure L i (put center i none)) ∧
    3*subtotal K (Refine.single L) + 105*subtotal K (surplusMark L) < 5*subtotal K (over L) ∧
    11*census 1 1 K + 88*subtotal K (surplusMark L) < 24*subtotal K (near L) := by
  refine ⟨double,cap,length,connected,full,totals.1,massSum,by decide +kernel,hub.1,
      fun i => ⟨(allGold i).1,purity (allGold i).1⟩,?_⟩
  rw [cheap.1,cheap.2,excess,incidence,totals.1]; decide

end Ternary.Active.Refine.Foot.Offset.HubEx
