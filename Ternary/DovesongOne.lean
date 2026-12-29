import Ternary.DovesongTotals

/-! A tail of multiplicity one can only have total mass one, two or four. -/
namespace Ternary.Dovesong
open Lower Chart
set_option maxHeartbeats 5180000
set_option maxRecDepth 5186

open Joint Gannet Nightjar
open scoped Classical
variable {d k : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}
open Skylarkfinch Crimsonchat Hawkeagle Graywing Quelea Whiteface Forestfinch
variable {v w : Fin 3}
open Antbird

theorem positive_count {c : Tail i} (hc : c ∈ rows L i) :
    1 ≤ copiesAt L i c := by
  obtain ⟨a,ha,e⟩ := listed.mp hc
  apply Nat.one_le_iff_ne_zero.mpr
  intro hn
  have hk : 1 = 0 := unfunded (v:=fun _ => 1) hn ha e
  contradiction

theorem once {c : Tail i} (hc : copiesAt L i c = 1) :
    ∃ a ∈ L, strip i a = c ∧ ∀ v, level L i v c = val i v a := by
  unfold copiesAt Graywing.units at hc
  induction L with
  | nil => contradiction
  | cons a L ih =>
    rw [total_cons] at hc
    by_cases he : strip i a = c
    · rw [ite_eq_left he] at hc
      have hz : Graywing.units L (strip i) (fun _ => 1) c = 0 := Nat.add_left_cancel hc
      refine ⟨a,List.mem_cons_self,he,fun v => ?_⟩
      have hn (b : Item d) (hb : b ∈ L) : strip i b ≠ c := by
        intro e
        have ht : 1 = 0 := unfunded hz hb e
        contradiction
      unfold level netAt
      rw [zsum_cons,ite_eq_left he]
      have hv : zsum L (fun b => if strip i b = c then val i v b else 0) = 0 := by
        clear hz hc ih
        induction L with
        | nil => rfl
        | cons b L ih =>
          rw [zsum_cons,ite_eq_right (hn b List.mem_cons_self),Int.zero_add]
          exact ih (fun u hu => hn u (List.mem_cons_of_mem b hu))
      rw [hv,Int.add_zero]
    rw [ite_eq_right he,Nat.zero_add] at hc
    obtain ⟨b,hb,e,g⟩ := ih hc
    refine ⟨b,List.mem_cons_of_mem a hb,e,fun v => ?_⟩
    unfold level netAt
    rw [zsum_cons,ite_eq_right he,Int.zero_add]
    exact g v

theorem lone {c : Tail i} (hc : copiesAt L i c = 1) :
    spans L i c = 1 ∨ spans L i c = 2 ∨ spans L i c = 4 := by
  obtain ⟨a,_,_,he⟩ := once hc
  unfold spans
  rw [he,he,he]
  unfold val
  rw [← Int.mul_add,← Int.mul_add]
  have hs (s : Side) : cell 0 s false + cell 1 s false + cell 2 s false = 1 ∨
      cell 0 s false + cell 1 s false + cell 2 s false = 2 := by
    cases s <;> rename_i v <;> revert v <;> decide
  rcases hs (axis a.1 i) with e|e <;> rw [e,price] <;> split <;> decide

end Ternary.Dovesong
