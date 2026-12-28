import Ternary.RosefinchMask

/-! A matching mask and panel cannot give disjoint parity sets. -/
namespace Ternary.Rosefinch
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

variable {b c : Box j} {r t : Box (j+1)}

theorem panel_mark (h : Panel L) (p : Twice L) (m : b∈L)
    {w : Window j} (hw : mark w b=1) : bit L w=1 := by
  induction j with
  | zero =>
    have e:=high_empty_dim p
    have z:=List.length_pos_of_mem m
    change high (total L (vol ()))=1
    unfold high at *
    omega
  | succ j ih =>
    obtain ⟨u,w⟩ := w
    rw [peel] at hw
    have hx := Nat.eq_one_of_mul_eq_one_right hw
    have hy := Nat.eq_one_of_mul_eq_one_left hw
    cases u with
    | some a =>
      have e := ih (panel_sub h (crop_row _ (some a))) (project_twice p a)
        (crop_mem m _ hx) hy
      unfold bit at *
      rw [letter_sum];exact e
    | none =>
      rcases fork h with g|⟨a,g⟩
      · have t : shows none b.1=0 := by
          have q := g b m
          cases e : b.1 <;> simp [e,zed] at q
          exact (by decide : ∀ x, shows none (.omitOne x)=0) _
        omega
      have t := project_twice p a
      rw [singleton_row g] at t
      have e := ih (b:=b.2) (panel_sub h (L:=Row L) (fun _ z => z)) t
        (List.mem_map_of_mem m) hy
      unfold bit at *
      rw [single_sum g,(by decide : ∀ x, overlap none (.one x)=1) a,Nat.one_mul]
      exact e

theorem pair_mark (s t : Side) (h : zed s=zed t) : ∃ u, shows u s=1 ∧ shows u t=1 := by
  have e : ∀ x y : Fin 3, ∃ a : Fin 3, shows (some a) (.omitOne x)=1 ∧
      shows (some a) (.omitOne y)=1 := by decide +kernel
  cases s <;> cases t <;> simp [zed] at h
  · refine ⟨none,?_,?_⟩ <;> exact (by decide : ∀ x, shows none (.one x)=1) _
  rename_i v w
  obtain ⟨x,hx,hy⟩ := e v w
  exact ⟨some x,hx,hy⟩

theorem cross (s : Same b c) : ∃ w, mark w b=1 ∧ mark w c=1 := by
  induction j with
  | zero => exact ⟨(),rfl,rfl⟩
  | succ j ih =>
    obtain ⟨u,hx,hy⟩ := pair_mark b.1 c.1 (s 0)
    obtain ⟨w,hb,hc⟩ := ih (b:=b.2) (c:=c.2) (fun i => s i.succ)
    exact ⟨(u,w),by rw [peel,hx,hb],by rw [peel,hy,hc]⟩

end Ternary.Rosefinch
