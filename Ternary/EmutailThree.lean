import Ternary.GliderwingSharp

/-! Three distinct occurrences at a common point. -/
namespace Ternary.Emutail
open Cycle Lift
set_option maxHeartbeats 6600000
set_option maxRecDepth 6606

open Rustywing Amberwing Greenbrow Nightbird
variable {d : Nat} {L : List Tile} {b : Tile}

theorem by_hist (u : Symmetric L) {b c : Tile} (k : b∈L) (p : b.Perm c) : c∈L := by
  apply List.count_pos_iff.mp
  rw [←u b c (fun t => p.count_eq t)]
  exact List.count_pos_iff.mpr k

theorem perm_sum {A B : List Tile} (x : Pt) (p : A.Perm B) :
    sumAt A x = sumAt B x :=
  by
    induction p with
    | nil => rfl
    | cons _ _ ih => rw [at_cons,at_cons,ih]
    | swap a b l => simp only [at_cons]; omega
    | trans _ _ ih iq => exact ih.trans iq

theorem three {a b c : Tile} {x : Pt} (p : a ≠ b) (q : a ≠ c) (r : b ≠ c)
    (i : a∈L) (j : b∈L) (k : c∈L)
    (f : inc a x = 1) (g : inc b x = 1) (h : inc c x = 1) : 3 ≤ sumAt L x := by
  have v := List.perm_cons_erase i
  have m : b ∈ L.erase a := (List.mem_cons.mp (v.mem_iff.mp j)).resolve_left (Ne.symm p)
  have n : c ∈ L.erase a := (List.mem_cons.mp (v.mem_iff.mp k)).resolve_left (Ne.symm q)
  have w := List.perm_cons_erase m
  have z : c ∈ (L.erase a).erase b := (List.mem_cons.mp (w.mem_iff.mp n)).resolve_left (Ne.symm r)
  rw [perm_sum x v, at_cons,perm_sum x w,at_cons,
    perm_sum x (List.perm_cons_erase z),at_cons,f,g,h]
  omega

theorem inhabit (b : Tile) : ∃ x : Pt, x.length=b.length ∧ inc b x = 1 := by
  induction b with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons a b ih =>
    obtain ⟨x,k,e⟩ := ih
    have t : ∃ i, a.hit i = 1 := by
      cases a with
      | one j | omitOne j => revert j; decide
    obtain ⟨i,w⟩ := t
    exact ⟨i::x,by simp [k],by rw [inc,w,e]⟩

end Ternary.Emutail
