import Ternary.LyrebirdToll

/-! Every pair colour pays oddly at the same window. -/
namespace Ternary.Lyrebird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay Kea DawnDim CometCore
open scoped Classical
open CometInd
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem odd_colour (p : FlareCut.Balanced L) {x : Window d}
    (z : Hot L i (KiteFace.star i x)) (v : Fin 3) :
    Active.count (bucket L i (.omitOne v)) x%2=1 := by
  obtain ⟨_,c,n⟩ := z
  rw [toll_eq] at n
  rw [NovaCover.freeCount] at c
  have g := NovaCover.singleCount L i v x
  have e (s) : Active.count (bucket L i s) x %2 =
      total (bucket L i s) (vol x) %2 := totalMod _ _
  have := e (.one v)
  have := e (.omitOne v)
  have := LimeFree.balance L i v x
  have := FlareCut.evenTotal p (extendAt x i (some v))
  omega

theorem hot_box (p : FlareCut.Balanced L) {x : Window d}
    (h : Hot L i (KiteFace.star i x)) (v : Fin 3) :
    ∃ a∈L, axis a i=.omitOne v ∧ 0<oddHit x (shrink a i) := by
  have e := odd_colour p h v
  obtain ⟨c,hc,f⟩ := witness (A:=bucket L i (.omitOne v)) (x:=x) (by omega)
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
  exact ⟨a,(List.mem_filter.mp ha).1,of_decide_eq_true (List.mem_filter.mp ha).2,f⟩

theorem tri (p : FlareCut.Balanced A) (h : Signal A j) : Tri A j := by
  cases d with
  | zero => exact Fin.elim0 j
  | succ d =>
    obtain ⟨w,z⟩ := h
    obtain ⟨x,rfl⟩ := star_view z.1
    intro v
    obtain ⟨a,ha,e,_⟩ := hot_box p z v
    exact ⟨a,ha,e⟩

theorem arrow (p : FlareCut.Balanced A) (h : Sends A j k) : Joint A j k := by
  cases d with
  | zero => exact Fin.elim0 j
  | succ d =>
    obtain ⟨n,w,z,ek⟩ := h
    obtain ⟨x,rfl⟩ := star_view z.1
    obtain ⟨u,rfl⟩ := old_onto j k n.symm
    have hx : axis x u=none := (old_window x j none u).symm.trans ek
    intro v
    obtain ⟨a,ha,e,g⟩ := hot_box p z v
    exact ⟨a,ha,e,by rw [←old_box];exact mark_one g hx⟩

end Ternary.Lyrebird
