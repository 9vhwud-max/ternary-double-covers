import Ternary.TattlerStep

/-! Recognizing a panel after a constant column. -/
namespace Ternary.Tattler
open Lower Chart
set_option maxHeartbeats 2610000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag
open DawnMix
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
open Bulbul Rosefinch

theorem pair_first (g : crop none B=[]) (b : Box (d+1)) (hb : b∈B) :
    ∃ i, b.1=.omitOne i := by
  cases e : b.1 with
  | omitOne i => exact ⟨i,rfl⟩
  | one i =>
    have t : shows none b.1=1 := by
      rw [e];exact (by decide : ∀ i, shows none (.one i)=1) i
    have m := crop_mem hb none t
    rw [g] at m
    contradiction

theorem good_letter (s : Side) : ∃ i, shows (some i) s=1 := by
  cases s <;> rename_i v <;> revert v <;> decide

theorem flat_row (g : flat B) (a : B≠[]) :
    ∃ v, crop (some v) B=Row B := by
  obtain ⟨b,hb⟩ : ∃ b, b∈B := by
    cases B with
    | nil => contradiction
    | cons b B => exact ⟨b,List.mem_cons_self⟩
  obtain ⟨v,p⟩ := good_letter b.1
  have y (t) (m : t∈B) : shows (some v) t.1=1 := by rw [g t m b hb,p]
  refine ⟨v,?_⟩
  clear g a hb
  induction B with
  | nil => rfl
  | cons b B ih =>
    have q := ih (fun t m => y _ (List.mem_cons_of_mem b m))
    rw [crop,y b List.mem_cons_self,ite_eq_left rfl,q]
    rfl

theorem pair_panel (p : Pure L) : Panel L := by
  induction d with
  | zero => intro i;exact Fin.elim0 i
  | succ d ih =>
    have h : Pure (Row L) := by
      intro b m
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp m
      exact (Greenshank.pure_tail (p a ha)).1
    intro i
    cases i using Fin.cases with
    | zero =>
      left;intro b m
      obtain ⟨v,e⟩ := (Greenshank.pure_tail (p b m)).2
      change zed b.1=0
      rw [e]
      rfl
    | succ j =>
      rcases ih h j with q|⟨v,q⟩
      · left;exact fun b m => q b.2 (List.mem_map.mpr ⟨_,m,rfl⟩)
      · right;exact ⟨v,fun b m => q b.2 (List.mem_map.mpr ⟨_,m,rfl⟩)⟩

end Ternary.Tattler
