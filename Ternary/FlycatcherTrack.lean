import Ternary.FlycatcherInvoice

/-! Joint-colour certificates for mixed covers in every dimension. -/
namespace Ternary.Flycatcher
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

/-- An order on the coordinates, with a joint-colour test at every
node of the four-cut tree. No disjointness condition on the sheets. -/
def Track : {j : Nat} → List (List (Box j)) → (Sheet j → Prop) → Prop
  | 0, _, _ => True
  | d+1, V, Y => Narrow Y ∧ ∃ Z : Sheet d → Prop,
      (∀ e, Y e → Z e.2) ∧ (∀ C∈V, Shield C Z) ∧ ∀ u, Track (descend u V) Z

theorem secure {Y : Sheet j → Prop} (he : Solid A) (hp : Track A Y) :
    Funded A Y := by
  induction j with
  | zero => trivial
  | succ j ih =>
    obtain ⟨hn,Z,hr,hs,hp⟩ := hp
    obtain ⟨F,hi,hf⟩ := pay_new he hs
    exact ⟨hn,F,fun _ => Z,hi,hf,fun e hy _ _ => hr e hy,
      fun u => ih (solid_children he u) (hp u)⟩

theorem flatten_count (A : List (List (Box j))) :
    A.flatten.length=total A List.length := by
  induction A with
  | nil => rfl
  | cons C A ih => rw [List.flatten_cons,List.length_append,total_cons,ih]

theorem flatten_bit {w : Window j} (h : Solid A)
    (hz : ∀ C∈A, bit C w=0) : bit A.flatten w=0 := by
  induction A with
  | nil => simp [bit]
  | cons C A ih =>
    have hb := hz C List.mem_cons_self
    have he := h C List.mem_cons_self w
    have hi := ih (fun D hd => h D (List.mem_cons_of_mem _ hd))
      (fun D hd => hz D (List.mem_cons_of_mem _ hd))
    have ha : total (C++A.flatten) (vol w) =
        total C (vol w)+total A.flatten (vol w) := by simp [total]
    unfold bit at hb hi ⊢
    rw [List.flatten_cons,ha]
    omega

theorem mixed_filled (h : DawnMix.Mixed A.flatten M) (he : Solid A) :
    Filled A M [] := by
  intro w
  by_cases hp : ∃ C∈A, Active C w
  · exact .inr (.inl hp)
  have hz (C) (hc : C∈A) : bit C w=0 := by
    apply Classical.byContradiction
    exact fun hn => hp ⟨C,hc,.inl hn⟩
  have := mixed_charge h w
  rw [flatten_bit he hz] at this
  exact .inr (.inr (by omega))

theorem tracked {Y : Sheet j → Prop} (h : DawnMix.Mixed A.flatten M)
    (he : Solid A) (hp : Track A Y) : 2^j+groups A ≤ A.flatten.length+M.length := by
  have hb := ledger he (secure he hp) (by simp) (mixed_filled h he)
  rw [flatten_count]
  exact hb

theorem ordinary {Y : Sheet j → Prop} (h : DawnMix.Mixed L M) (hp : Track [L] Y) :
    2^j+Greylag.live L ≤ L.length+M.length := by
  have hm : DawnMix.Mixed [L].flatten M := by simpa using h
  have he : Solid [L] := by simpa [Solid,Even] using even (mixed_even h)
  simpa [groups] using tracked hm he hp

end Ternary.Flycatcher
