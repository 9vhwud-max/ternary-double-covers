import Ternary.TiliaTrace

/-! The bill is the support size plus the number of full support lines. -/
namespace Ternary.Tilia
open Lower Chart FiberPair Junco
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

open scoped Classical
variable {I J K : Ax} {L M A B : Fam} {i j k l : Nat} {a b c : Z} {x y p q : W}

variable {d : Nat}

theorem marks_even (f : Point d → Nat) (e : ∀ t, f t % 2 = 0) :
    marks f = 0 := by
  have u : f = fun t => 2*(f t / 2) := by
    funext t;have := e t;omega
  rw [marks,u]
  have m (c : Window d) : mass c (fun t => 2*(f t / 2)) % 2 = 0 := by
    rw [mass_mul];omega
  simp only [m,census_const,Nat.zero_mul]

theorem parity (f : Point d → Nat) (fit : ∀ w, f (proj d w) = freq (axes d) L w) :
    marks f = weight (axes d) (fun t => freq (axes d) L t % 2) := by
  induction d generalizing L with
  | zero => exact congrArg (fun z => z % 2) (fit (fun _ => 0))
  | succ d ih =>
    have cut_eq (v) (w) : f (v,proj d w) = freq (axes d) (cut L d v) w := by
      rw [←proj_put d w v,fit,head_freq]
    have free : marks (d:=d) (fun t => sum3 fun v => f (v,t)) = 0 := by
      apply marks_even
      intro t;obtain ⟨w,rfl⟩ := realize t
      simp only [cut_eq,triple_freq]
      omega
    rw [marks_step,free,Nat.zero_add]
    have a (v) := ih (L:=cut L d v) (fun t => f (v,t)) (cut_eq v)
    conv => rhs;rw [axes,wt_cons _ _ (by simp [axes_mem])]
    simp only [sum3,a,slice_freq (I:=axes d) (i:=d) (by simp [axes_mem])]

theorem bill_identity (f : Point d → Nat) (h : Valid (axes d) L)
    (fit : ∀ w, 2*f (proj d w) = freq (axes d) L w) :
    2*marks f = 2^d*L.length + 2*full (axes d) L := by
  induction d generalizing L with
  | zero =>
    have u := fit (fun _ => 0)
    simpa only [marks,axes,census,mass,full,total_nil,Nat.pow_zero,Nat.one_mul,Nat.mul_zero,Nat.add_zero] using
      (show 2*(f ()%2) = L.length by
        have z := h (fun _ => 0)
        simp only [axes,proj,freq,hitOn,total_const,Nat.one_mul] at z u
        omega)
  | succ d ih =>
    have nd := axes_nodup (d+1)
    have hd : d ∈ axes (d+1) := List.mem_cons_self
    have ed : (axes (d+1)).erase d = axes d := by simp [axes]
    have val (v) : Valid (axes d) (cut L d v) := by
      simpa only [ed] using h.slice nd hd v
    have cut_eq (v) (w) : 2*f (v,proj d w) = freq (axes d) (cut L d v) w := by
      rw [←proj_put d w v,fit,head_freq]
    have free : marks (d:=d) (fun t => sum3 fun v => f (v,t)) =
        line (axes (d+1)) L d := by
      rw [parity (L:=L)]
      · rw [line,ed,single]
        apply congrArg (weight (axes d));funext t
        have e := size_cap h nd hd t
        dsimp only at e;rw [ed] at e
        have r : freq (axes d) L t = sum3 (fun v => freq (axes d) (part L d v) t) :=
          FiberPair.split3 _ _ _
        simp only [sum3] at r
        split <;> omega
      · intro w
        have u := triple_freq L d w
        have := cut_eq 0 w;have := cut_eq 1 w;have := cut_eq 2 w
        simp only [sum3] at *;omega
    have child (v) := ih (fun t => f (v,t)) (val v) (cut_eq v)
    have sz := len3 L d
    have s (v) := congrArg (fun x => 2^d*x) (len_cut L d v)
    have z := congrArg (fun x => 2^d*x) sz
    have u := s 0;have v := s 1;have w := s 2
    have := child 0;have := child 1;have := child 2
    rw [marks_step,free,full_slice L nd hd,ed,Nat.pow_succ]
    simp only [sum3,Nat.mul_add,Nat.mul_assoc] at z u v w ⊢
    rw [Nat.mul_left_comm (2^d) 2]
    omega

end Ternary.Tilia
