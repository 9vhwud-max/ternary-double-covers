import Ternary.GannetShield

/-! Price only unresolved vertices, at most two with a clear direction. -/
namespace Ternary.Gannet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint
variable {d : Nat} {r : Point d} {m : Word Bool d} {b c : Box d}

variable {a : Item d} {L : List (Item d)} {i : Fin d}


def drawn (L : List (Item d)) (r : Point d) (m : Word Bool d) :=
  total L (fun a => (-bid r m a).toNat)

def Safe (L : List (Item d)) (r : Point d) (m : Word Bool d) :=
  ∃ a∈L, bid r m a<0 ∧ Shield L r m a

def Protected (L : List (Item d)) (r : Point d) :=
  ∀ m, (∃ a∈L, bid r m a<0) → Safe L r m

open scoped Classical in
noncomputable def loss (L : List (Item d)) (r : Point d) (m : Word Bool d) :=
  if Safe L r m then 0
  else if ∃ i, Clear L r m i then min 2 (drawn L r m - 2*tickets L r m)
  else drawn L r m - 2*tickets L r m

theorem gross (h : Covers L) (r : Point d) (m : Word Bool d) :
    revenue L r m ≤ 2 + drawn L r m := by
  have ht : zsum L (fun a => (money r m a : Int)) ≤
      zsum L (fun a => bid r m a+((-bid r m a).toNat : Int)) := by
    apply zsum_le
    intro a _
    unfold money; split <;> omega
  rw [zsum_cast,zsum_plus,bid_total h,zsum_cast] at ht
  unfold revenue drawn; omega

theorem ledger (h : Covers L) (r : Point d) (m : Word Bool d) :
    revenue L r m ≤ 2*headcount L r m + 2*tickets L r m + loss L r m := by
  by_cases he : 2*headcount L r m < revenue L r m
  · have hp : 0 < headcount L r m := nick_pos he
    have ht := gross h r m
    unfold loss
    split
    · next hs =>
      obtain ⟨a,ha,hn,hb⟩ := hs
      have := shielded h ha hn hb
      omega
    · split
      · next hc =>
        obtain ⟨i,hi⟩ := hc
        have : revenue L r m ≤ 4 := cap h hi
        omega
      · omega
  omega

theorem loss_zero (hp : Protected L r) (m : Word Bool d) :
    loss L r m = 0 := by
  by_cases e : ∃ a∈L, bid r m a<0
  · exact ite_eq_left (hp m e)
  have ht : drawn L r m = 0 := by
    unfold drawn
    have hx : total L (fun a => (-bid r m a).toNat) ≤ total L (fun _ => 0) :=
      total_le _ _ _ (fun a ha => by
        have hn : ¬bid r m a<0 := fun hn => e ⟨a,ha,hn⟩
        omega)
    rw [total_const,Nat.zero_mul] at hx
    omega
  unfold loss; split
  · rfl
  · split <;> omega

end Ternary.Gannet
