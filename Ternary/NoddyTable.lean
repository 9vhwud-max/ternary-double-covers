import Ternary.MynahFork

/-! Combined price and change of potential on three letter cuts. -/
namespace Ternary.Noddy
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay Kea Lyrebird Motmot Mynah
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


/-- The potential is in eighths of a box. Only arguments through six will be used. -/
def stake (s : Nat) := if s=6 then 6 else if s=5 then 3 else if s=4 then 1 else 0

def net (s c : Nat) :=
  if c=0 then 0 else if s=6 then (if c=2 then 7 else 2)
  else if s=5 then 4 else if s=4 then 6 else 8

def Check (s a b c k : Nat) : Prop :=
  3*k≤s → a+k≤s → b+k≤s → c+k≤s → a+b+c≤2*s →
    stake a+stake b+stake c+8*k ≤ 2*stake s + net s k

instance (s a b c k : Nat) : Decidable (Check s a b c k) := by
  unfold Check;infer_instance

theorem table_zero : ∀ s a b c : Fin 7, Check s a b c 0 := by decide +kernel
theorem table_one : ∀ s a b c : Fin 7, Check s a b c 1 := by decide +kernel
theorem table_two : ∀ s a b c : Fin 7, Check s a b c 2 := by decide +kernel

theorem numbers {s a b c k : Nat} (p : s≤6) (q : 3*k≤s) (u : a+k≤s) (v : b+k≤s)
    (w : c+k≤s) (t : a+b+c≤2*s) :
    stake a+stake b+stake c+8*k ≤ 2*stake s + net s k := by
  have h : k=0 ∨ k=1 ∨ k=2 := by omega
  have g : ∀ s a b c : Fin 7, Check s a b c k := by
    rcases h with rfl|rfl|rfl
    · exact table_zero
    · exact table_one
    exact table_two
  exact g ⟨s,by omega⟩ ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ q u v w t

end Ternary.Noddy
