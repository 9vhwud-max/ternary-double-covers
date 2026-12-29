import Ternary.WekaFan

/-! An actual loss requires a pressure window, and every pressure edge lifts under cuts. -/
namespace Ternary.Weka
open Lower Chart
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
open Treecreeper
variable {X : Path (Fin d)} {j : Fin (d+1)} {u : Cut}
open Broadbill Fernbird
theorem upwards {i : Fin d} {x : Window d}
    (a : Pressure (takeCut L j u) i x) :
    Pressure L (old j i) (extendAt x j u) := by
  obtain ⟨b,c,y,e,r,t⟩ := a
  refine ⟨(old_window _ _ _ _).trans b,by rw [count_cut];exact c,
    fun v => extendAt (y v) j u,fun v => (old_window _ _ _ _).trans (e v),?_,?_⟩
  · intro v k h
    by_cases z : k=j
    · subst k;rw [at_new,at_new]
    obtain ⟨k,rfl⟩ := old_onto j k z
    rw [old_window,old_window]
    exact r v k (fun l => h (congrArg (old j) l))
  simp only [count_cut];exact t

theorem moves {i k : Fin d} (r : Spoke (takeCut L j u) i k) :
    Spoke L (old j i) (old j k) := by
  obtain ⟨h,x,t,y⟩ := r
  exact ⟨fun e => h (old_inj j _ _ e),_,upwards t,(old_window _ _ _ _).trans y⟩

theorem signal (p : FlareCut.Balanced L) {x : Window d}
    (a : Active.count (singles L j) x=0) (m : flow L j x%2=1)
    {k : Fin d} (b : axis x k=none) : Spoke L j (old j k) :=
  ⟨old_ne _ _,_,(exact_test p x j).mpr ⟨a,m⟩,(old_window _ _ _ _).trans b⟩

theorem to_joint (p : FlareCut.Balanced A) {i k : Fin d} (r : Spoke A i k) :
    Joint A i k := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    obtain ⟨e,x,t,b⟩ := r
    obtain ⟨y,a⟩ := peel x i
    rw [t.1] at a
    subst x
    obtain ⟨k,rfl⟩ := old_onto i k e
    rw [old_window] at b
    obtain ⟨z,v⟩ := (exact_test p y i).mp t
    exact touches p z v b

theorem lost (p : FlareCut.Balanced L) {x : Window d}
    (h : Paid L U (KiteFace.star j x)) (z : ¬Paid (singles L j) (singles U j) x) :
    Pressure L j (extendAt x j none) := by
  refine (exact_test p x j).mpr ⟨?_,released h z⟩
  unfold Paid NovaCover.mark at z
  split at z <;> omega

theorem loss_spoke (p : FlareCut.Balanced L) {x : Window d}
    (h : Paid L U (KiteFace.star j x)) (z : ¬Paid (singles L j) (singles U j) x)
    {k : Fin d} (b : axis x k=none) : Spoke L j (old j k) :=
  ⟨old_ne _ _,_,lost p h z,(old_window _ _ _ _).trans b⟩

end Ternary.Weka
