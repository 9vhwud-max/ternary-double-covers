import Ternary.RedstartEvery

/-! A single list represents each prescribed pressure on the entire inactive slice. -/
namespace Ternary.Stilts
open Lower Chart
set_option maxHeartbeats 3270000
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
variable {i : Fin d} {N : List (Box d)} {Y : Path (Fin d)}
open Songlark Treepie
open Tinkerbird
open Trogon Elepaio
open Redstart
/-- Encode one pressure direction before fixing any exterior variables. -/
def shadow : {d : Nat} → List (Box d) → Fin d → List (Box d)
  | 0, _, i => Fin.elim0 i
  | _+1, L, j => (column L j 0).map (fun b => extendAt b j (Side.one 0))

theorem decode (p : FlareCut.Balanced A) {w : Window d}
    (e : axis w i=none) (z : Active.count A w=0) :
    bit (shadow A i) w=unit (Weka.Pressure A i w) := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    obtain ⟨x,y⟩ := peel w i
    rw [e] at y
    subst w
    rw [count_cut] at z
    change Active.count (singles A i) x=0 at z
    unfold bit
    rw [shadow,count_cut]
    change Active.count (singles _ i) x%2=_
    rw [Woodswallow.pad,Fernbird.common p z]
    by_cases a : flow A i x%2=1
    · rw [yes ((Weka.exact_test p x i).mpr ⟨z,a⟩)]
      exact a
    rw [no (fun h => a ((Weka.exact_test p x i).mp h).2)]
    omega

theorem active (p : FlareCut.Balanced A) (e : (i,none)∈X) (z : mass id A X=0)
    {w : Window d} (a : Along X w) :
    bit (shadow A i) w=unit (Weka.Pressure A i w) :=
  decode p (a _ e) (zero_marks z a)

theorem clear (r : Weka.Guard A X) (e : (i,none)∈X) (z : mass id A X=0)
    {w : Window d} (a : Along X w) (t : External X w) : bit (shadow A i) w=0 := by
  rw [active r.even e z a]
  obtain ⟨k,b,g⟩ := t
  have n : k≠i := by intro h;subst k;exact b (List.mem_map.mpr ⟨_,e,rfl⟩)
  exact no (fun y => r.closed i e k b ⟨n,w,y,g⟩)

end Ternary.Stilts
