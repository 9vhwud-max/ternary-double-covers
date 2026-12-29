import Ternary.ScarletwingEnds

/-! Two common regions valid simultaneously for every source of order at most seven. -/
namespace Ternary.Scarletwing
open Lower Chart
set_option maxHeartbeats 3700000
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
open Weka
variable {i : Fin d} {x : Window d}
open Browncreeper
variable {D Q : List (Box d)} {J K : List (Fin d)} {q r : Nat}
variable {W : List (Window d)} {Y : List (Window (d+1))}
open Hornedowl
variable {b c e k : Nat}
open Mistletoebird Meadowlark
open Rosyfinch
variable {m w s : Nat}
open Bristlebird
variable {E H : Fin d → Fin d → Prop}
open Cardinal
variable {n a t v : Nat} {P L₁ : Window d → Prop} {F : Fin d → Window d → Prop}
open Gumleaf
variable {S T : Window d → Prop} {R : Window (d+1) → Prop}
open Longspur
open Bluefinch
open Whistler
variable {U₀ : Nat → Nat → Prop}
open Clapperrail
theorem direct_pass (l : 10≤d) (t : m≤2^d) : Passes d 7 m (Direct d) := by
  intro r a b
  refine ⟨2,?_⟩
  intro q w g
  by_cases h : r=1
  · subst r;exact first (by omega) t g.1
  have y : d=7+(d-7) := by omega
  by_cases z : r=7
  · subst r;exact seventh y t g.2
  exact through_six y t (by omega) (by decide : 1≤2) g.2 (by omega) (by omega)

theorem paired_pass (l : 10≤d) (t : m≤2^d) : Passes d 7 m (Paired d) := by
  intro r a b
  have y : d=7+(d-7) := by omega
  by_cases z : r=7
  · subst r;exact ⟨1,fun _ _ g => seventh_pair y t g.2⟩
  refine ⟨2,?_⟩
  intro q w g
  by_cases h : r=1
  · subst r;exact first (by omega) t g.1
  have m : 3^(d-7)≤4^(d-7) := Nat.pow_le_pow_left (by decide) _
  have v := g.2
  exact through_six y t (by omega) (by decide : 1≤1) (by omega) (by omega) (by omega)

end Ternary.Scarletwing
