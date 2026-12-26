import Ternary.RazorbillLow

/-! Summation annihilates terms not reading every variable. -/
namespace Ternary.Razorbill
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
open Peafowl
variable {α β : Type} {d n r s : Nat}

variable {J : List (Site α)} {f : Pairing α → Bool}

noncomputable def toggle (i : α) (x : Mask α) : Mask α :=
  fun j => if i = j then !x j else x j

theorem toggle_twice (i : α) (x : Mask α) : toggle i (toggle i x) = x := by
  funext j
  by_cases q : i = j <;> simp [toggle,q]

theorem toggle_bit (i : α) (x : Mask α) : toggle i x i = !x i := by
  simp [toggle]

theorem Base.missing (D : Base α) (lt : J.length < 2*D.axes.length) :
    ∃ c : Site α, c ∉ J := by
  let first : α → Site α := fun x => (false,x)
  let last : α → Site α := fun x => (true,x)
  let H := D.axes.map first ++ D.axes.map last
  have n : H.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨distinct_map D.nd (fun _ _ _ _ e => congrArg Prod.snd e),
      distinct_map D.nd (fun _ _ _ _ e => congrArg Prod.snd e),?_⟩
    intro x hx y hy e
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
    simp [first,last] at e
  by_cases v : ∃ c : Site α, c ∉ J
  · exact v
  have le := n.length_le_of_subset (l₂ := J) (by
    intro c _
    by_cases z : c ∈ J
    · exact z
    · exact False.elim (v ⟨c,z⟩))
  simp [H] at le
  omega

theorem Base.unread (D : Base α) (ctrl : Controls J f) (c : Site α)
    (ne : c ∉ J) : D.sigma f = false := by
  rcases c with ⟨b,i⟩
  cases b
  · apply pair_out D.simple (toggle i) (fun x => x i) _
      (fun _ _ => D.complete _) (toggle_twice i) (toggle_bit i)
    intro x
    apply parity_congr
    intro y _
    apply ctrl
    rintro ⟨t,j⟩ hj
    cases t
    · have g : i ≠ j := by rintro rfl; exact ne hj
      simp [readBit,toggle,g]
    · rfl
  · apply parity_off
    intro x _
    apply pair_out D.simple (toggle i) (fun x => x i) _
      (fun _ _ => D.complete _) (toggle_twice i) (toggle_bit i)
    intro y
    apply ctrl
    rintro ⟨t,j⟩ hj
    cases t
    · rfl
    · have g : i ≠ j := by rintro rfl; exact ne hj
      simp [readBit,toggle,g]

theorem Base.cancel (D : Base α) (low : Low n f) (lt : n < 2*D.axes.length) :
    D.sigma f = false := by
  induction low with
  | atom h q =>
    obtain ⟨c,ne⟩ := D.missing (Nat.lt_of_le_of_lt h lt)
    exact D.unread q c ne
  | add _ _ a b => rw [D.plus,a,b]; rfl

end Ternary.Razorbill
