import Ternary.FreesiaMajoritySelect

/-! Record all ordered head labels at once. -/
namespace Ternary.FreesiaTable
open Cycle Lift
set_option maxHeartbeats 17200000
set_option maxRecDepth 17206

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPairs
open FreesiaScale
open FreesiaDraw
open FreesiaPaint
open FreesiaMajority
def entries (f : InkAt α β) (x t : List α) :=
  (product x x).map fun p => f (p.1::t) p.2

def Fixed (x : List α) (P R : List α → Prop) (f : InkAt α β) :=
  (∀ t, R t → common P x t) ∧
  ∀ t, R t → ∀ u, R u → ∀ a ∈ x, ∀ b ∈ x, f (a::t) b=f (a::u) b

theorem fix_table (P : List α → Prop) (f : InkAt α β) (x : List α)
    (z : List β) : Fixed x P (fibre (common P x) (entries f x) z) f := by
  refine ⟨fun _ h => h.1,?_⟩
  intro t ht u hu a ha b hb
  have e := ht.2.trans hu.2.symm
  unfold entries at e
  exact read_vec e ((product_mem a b x x).mpr ⟨ha,hb⟩)

end Ternary.FreesiaTable
