import Ternary.KiteFaceRow

/-! Every window missed by singleton marks forces a non-bipartite graph of
true, noncontainment intersections. -/
namespace Ternary.KiteFace
open Lower Chart DawnMix HaloAxis SupportCode Beacon CometInd
open Active Active.Refine Active.Refine.Foot.Offset.Carrier
set_option maxHeartbeats 2400000
variable {d : Nat} {A M X Y : List (Box (d+1))}

def due (A M : List (Box (d+1))) (i : Fin (d+1)) (x : Window d) :=
  R A i x + 2*R M i x
def empty (A M : List (Box (d+1))) (i : Fin (d+1)) (x : Window d) :=
  if due A M i x = 0 then 1 else 0
def reserve (A M : List (Box (d+1))) (i : Fin (d+1)) :=
  census 1 1 fun x => due A M i x - 2
def debt (A M : List (Box (d+1))) (i : Fin (d+1)) := census 1 1 (empty A M i)

theorem balance (h : Mixed A M) : FlareCut.Balanced A := by
  intro t;have := h t;omega

theorem marked (h : Mixed A M) (x : Window (d+1)) :
    (total A (vol x) + 2*total M (vol x)) % 4 = 2 := by
  rw [←mass_tally,←mass_tally,←mass_mul,←mass_add,funext h,mass_two]

theorem cold (h : Mixed A M) (i : Fin (d+1)) (x : Window d) (e : due A M i x = 0) :
    Active.count A (star i x) = 0 ∧ CometCore.bit A (star i x) = 1 := by
  have p : Active.count M (star i x) % 2 = total M (vol (star i x)) % 2 :=
    totalMod _ _
  have v := marked h (star i x)
  rw [marks] at p
  unfold due at e
  rw [marks,CometCore.bit]
  omega

theorem tripleAt (h : Mixed A M) (i : Fin (d+1)) (x : Window d) :
    3*empty A M i x ≤ duos A (HaloLiftAxis.clean (star i x)) := by
  rw [empty];split
  · rename_i e
    obtain ⟨a,b⟩ := cold h i x e
    rw [←HaloLiftAxis.cleanTotal _ _ a]
    have := FlareCut.marked (balance h) (star i x)
    omega
  omega

theorem cutAt (h : Mixed A M) (i : Fin (d+1)) (x : Window d)
    (p : A.Perm (X++Y)) :
    empty A M i x ≤ duos X (HaloLiftAxis.clean (star i x)) +
      duos Y (HaloLiftAxis.clean (star i x)) := by
  rw [empty];split
  · rename_i e
    obtain ⟨a,b⟩ := cold h i x e
    have f : Active.count A (star i x) = Active.count X (star i x) + Active.count Y (star i x) := by
      have t {L K : List (Box (d+1))} (q : L.Perm K) :
          Active.count L (star i x) = Active.count K (star i x) := by
        induction q with
        | nil => rfl
        | cons _ _ ih => simp only [Active.count,total_cons] at *;omega
        | swap => simp only [Active.count,total_cons];omega
        | trans _ _ a b => exact a.trans b
      rw [t p];simp [Active.count,total]
    rw [←HaloLiftAxis.cleanTotal _ _ (show Active.count X (star i x)=0 by omega),
        ←HaloLiftAxis.cleanTotal _ _ (show Active.count Y (star i x)=0 by omega)]
    have := HaloLiftAxis.coldCut (balance h) p _ a;omega
  omega

theorem triple (h : Mixed A M) (i : Fin (d+1)) :
    3*debt A M i ≤ 2^d*graph i A := by
  have z := census_mono 1 1 (tripleAt h i)
  rw [census_mul,cost] at z;exact z

theorem mono (h : Mixed A M) (i : Fin (d+1)) (p : A.Perm (X++Y)) :
    debt A M i ≤ 2^d*(graph i X + graph i Y) := by
  have z := census_mono 1 1 (fun x => cutAt h i x p)
  rw [census_add,cost,cost,←Nat.mul_add] at z;exact z

theorem account (h : Mixed A M) (i : Fin (d+1)) :
    2^d*(total A (HaloAxis.flag i) + 2*total M (HaloAxis.flag i)) + 2*debt A M i =
      2*(2^d*2^d)+reserve A M i := by
  have e (x : Window d) : due A M i x + 2*empty A M i x = 2+(due A M i x - 2) := by
    have := (localPrice h i x).1
    rw [empty];split <;> unfold due at * <;> omega
  have z := congrArg (census 1 1) (funext e)
  simp only [census_add,census_mul,census_const,show 1+3*1=2*2 by rfl,Nat.mul_pow] at z
  have a : census 1 1 (due A M i) =
      2^d*(total A (HaloAxis.flag i)+2*total M (HaloAxis.flag i)) := by
    unfold due
    rw [census_add,census_mul,(counts A i).2,(counts M i).2];grind
  rw [a] at z;exact z

end Ternary.KiteFace
