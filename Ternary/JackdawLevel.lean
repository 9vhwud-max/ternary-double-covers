import Ternary.JackdawOrders

/-! Induction statements for one and two protected coordinates. -/
namespace Ternary.Jackdaw
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}

def Stop (A : List (Box d)) (i : Fin d) := ∀ j, ¬Joint A i j

def Back (A : List (Box d)) (j i : Fin d) := ∀ k, Joint A j k → k=i

def Short (A : List (Box d)) (i : Fin d) :=
  Thin A i ∧ ∀ j, Joint A i j → Back A j i

/-- Only windows with a star outside the two indicated coordinates
are tested. -/
def Outside (A M : List (Box d)) (i j : Fin d) :=
  ∀ x, (∃ k, k≠i ∧ k≠j ∧ axis x k=none) → Paid A M x

def Weak (A M : List (Box d)) (i : Fin d) :=
  Enough A M 2 ∧ (¬Same A i → 2^d ≤ A.length+M.length)

structure Stage (d : Nat) : Prop where
  plain : ∀ A M : List (Box d), FlareCut.Balanced A → Series A →
    ∀ e, e≤1 → CheckAt A M e → Enough A M e
  stop : ∀ A M : List (Box d), FlareCut.Balanced A → Series A →
    ∀ i, Stop A i → Spare A M i → Weak A M i
  short : ∀ A M : List (Box d), FlareCut.Balanced A → Series A →
    ∀ i, Short A i → Spare A M i → Enough A M 2
  duo : ∀ A M : List (Box d), FlareCut.Balanced A → Series A →
    ∀ i j, i≠j → Back A i j → Back A j i → Tri A i → Tri A j →
      Outside A M i j → 2^d ≤ A.length+M.length+1

theorem first_stage : Stage 0 :=
  ⟨fun _ _ p _ => at_zero.basic _ _ p (fun i => Fin.elim0 i),
   fun _ _ _ _ i => Fin.elim0 i,fun _ _ _ _ i => Fin.elim0 i,
   fun _ _ _ _ i => Fin.elim0 i⟩

theorem stop_child {i : Fin (d+1)} {k : Fin d}
    (r : Child L i A) (g : Back L (old i k) i) : Stop A k :=
  fun j a => old_ne i j (g _ (joint_old r a))

end Ternary.Jackdaw
