import Ternary.MyrtlefinchSign

/-! Any chosen clear subfamily forces simultaneous divisibility. -/
namespace Ternary.Owletnightjar
open Lower Chart
set_option maxHeartbeats 5030000
set_option maxRecDepth 5036

open Joint Gannet Nightjar
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i j k l : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}
open Blossomhead
variable {D E : Fan d}
open Eagleowl
open Sapphirefly
open Leaftosser
open Myrtlefinch

theorem taxed {c : Box d} (h : ∀ i, D i →
    axis m i = true ∧ axis c i = .omitOne (axis r i)) :
    ∃ n : Int, raw r c m = 2^spanD D * n := by
  induction d with
  | zero => exact ⟨1,rfl⟩
  | succ d ih =>
    obtain ⟨n,hn⟩ := ih (D:=fun i : Fin d => D i.succ) (r:=r.2) (c:=c.2) (m:=m.2)
      (fun i hi => h i.succ hi)
    rw [span_cons,raw_cons,hn]
    by_cases e : D 0
    · have ht : m.1=true ∧ c.1=.omitOne r.1 := h 0 e
      refine ⟨n,?_⟩
      rw [ite_eq_left e,ht.1,ht.2,(omitted r.1).2,Int.pow_add,Int.pow_one]
      ac_rfl
    refine ⟨cell r.1 c.1 m.1*n,?_⟩
    rw [ite_eq_right e,Nat.zero_add]
    ac_rfl

theorem width_cap (h : Covers L) (ha : a ∈ L) (hu : money r m a = 4)
    (ht : ∀ i, D i → Clear L r m i) : spanD D ≤ 2 := by
  have hv : bid r m a = 4 := by
    unfold money at hu
    split at hu <;> omega
  obtain ⟨n,hn⟩ := taxed (D:=D) (r:=r) (c:=a.1) (m:=m)
    (fun i hi => forced h (ht i hi) ha (by omega))
  by_cases hh : 3 ≤ spanD D
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hh
    have hw : bid r m a = 8*(price a * 2^j * n) := by
      rw [bid,hn,hj,Int.pow_add,show (2:Int)^3=8 by decide]
      ac_rfl
    omega
  omega

end Ternary.Owletnightjar
