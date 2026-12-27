import Ternary.FlycatcherLedger

/-! The simultaneous bound with arbitrary incoming exceptions. -/
namespace Ternary.Flycatcher
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

theorem live_mem {C : List (Box j)} (hc : C∈A) (hp : C≠[]) :
    0 < groups A := by
  unfold groups
  induction A with
  | nil => cases hc
  | cons D A ih =>
    rw [total_cons]
    rcases List.mem_cons.mp hc with he|ht
    · subst D
      have : Greylag.live C = 1 := by simp [Greylag.live,hp]
      omega
    have := ih ht
    omega

theorem cost_zero (A : List (List (Box 0))) (h : Solid A) :
    groups A+groups A ≤ total A List.length := by
  unfold groups
  induction A with
  | nil => exact Nat.le_refl _
  | cons C A ih =>
    have hc := h C List.mem_cons_self ()
    have he : total C (vol (d:=0) ()) = C.length := by
      change total C (fun _ => 1)=_
      rw [total_const,Nat.one_mul]
    rw [he] at hc
    have hi := ih (fun D hd => h D (List.mem_cons_of_mem _ hd))
    rw [total_cons,total_cons]
    have hl : Greylag.live C+Greylag.live C ≤ C.length := by
      unfold Greylag.live; split <;> omega
    omega

theorem endpoint {A : List (List (Box 0))} {M : List (Box 0)} {R : List (Sheet 0)}
    (h : Solid A) (ht : Filled A M R) :
    1+groups A ≤ size A M+R.length := by
  have hh := cost_zero A h
  unfold size
  rcases ht () with ⟨e,he,_⟩|⟨C,hc,ha⟩|hm
  · have := List.length_pos_of_mem he
    omega
  · have hn : C≠[] := by
      rintro rfl
      simp [Active,bit] at ha
    have := live_mem hc hn
    omega
  cases M with
  | nil => exact False.elim (hm rfl)
  | cons a M => rw [List.length_cons];omega

/-- All debt is local to the present branch. Repeated or masked groups
need not have disjoint support, even at the initial node. -/
theorem ledger {R : List (Sheet j)} {Y : Sheet j → Prop} (h : Solid A)
    (hp : Funded A Y) (hr : ∀ e∈R, Y e) (ht : Filled A M R) :
    2^j+groups A ≤ size A M+R.length := by
  induction j with
  | zero => exact endpoint h ht
  | succ j ih =>
    obtain ⟨hn,F,Z,hf,hz,hy,hd⟩ := hp
    have hc : Compact R := fun a ha b hb => hn a (hr a ha) b (hr b hb)
    obtain ⟨Q,hq,hc⟩ := compress R hc
    have hs (u : Cut) (e) (he : e∈child Q F u) : Z u e := by
      rcases List.mem_append.mp he with he|he
      · obtain ⟨a,ha,hx,rfl⟩ := cut_mem.mp he
        exact hy a (hr a ((hq a).mp ha)) u hx
      cases u with
      | none => exact hz e he
      | some v => simp at he
    have hw := four_mono (f:=fun u => 2^j+groups (descend u A))
      (g:=fun u => size (descend u A) (crop u M)+(child Q F u).length)
      (fun u => ih (solid_children h u) (hd u) (hs u) (propagate ht hq hf u))
    have c : Greylag.four (fun _ => 2^j) = 4*2^j := by simp only [Greylag.four]; omega
    rw [four_add,four_add,step_cost,c,child_sum] at hw
    have := hf.2
    rw [Nat.pow_succ]
    omega

end Ternary.Flycatcher
