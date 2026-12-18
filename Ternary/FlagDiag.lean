import Ternary.Flag
import Ternary.FlagDiagWalk

/-! Aggregate the extra slack from coincident directions in the flag
inequality. Each of the three choices of a repeated pair contributes
a net 5*k*q, cancelling 5*q after division by 3*k. -/
namespace Ternary.Chart.Cube
open Lower

namespace Flag
variable {d : Nat} (b : Box d)

private theorem diagonal (i : Fin d) (z : Nat) :
    ps b (fun j => if i=j then z else 0) = pairDir b i*z := by
  have eq : (fun j => pairDir b j * (if i=j then z else 0)) =
      fun j => pairDir b i*z * (if j=i then 1 else 0) := by
    funext j
    by_cases h : i=j
    · subst j; simp
    · simp [h,Ne.symm h]
  rw [ps,eq,sumI_mul,sumI_delta,Nat.mul_one]

private theorem repeat_dir (x : Fin d → Nat) :
    ps b (fun i => pairDir b i * x i) = ps b x := by
  unfold ps
  apply congrArg sumI
  funext i
  unfold pairDir
  cases h : axis b i <;> simp [h,isPair]

private theorem rotate (g : Fin d → Fin d → Fin d → Nat) :
    tr b (fun i j k => g j k i) = tr b g :=
  (swap_left b (fun i j k => g i k j)).trans (swap_right b g)

private theorem cyclic (g : Fin d → Fin d → Fin d → Nat) :
    tr b (fun i j k => g i j k + g j k i + g k i j) = 3 * tr b g := by
  have r := rotate b (fun i j k => g j k i)
  rw [add_tr,add_tr,r,rotate]
  omega

private theorem diag_total (x : Fin d → Nat) (p : Nat) :
    tr b (fun i j k =>
      (if i=j then p*(if p=10 then x i else x k) else 0) +
      (if j=k then p*(if p=10 then x j else x i) else 0) +
      (if k=i then p*(if p=10 then x k else x j) else 0)) =
      3*pairs b*(p*ps b x) := by
  let g := fun i j k => if i=j then p*(if p=10 then x i else x k) else 0
  rw [cyclic b g, ← swap_right]
  unfold g tr
  by_cases he : p=10
  · simp only [he,ite_true, diagonal, ps_const, repeat_dir, ps_left]
    grind
  · simp only [he,ite_false, diagonal, ps_left, ps_right]
    have hh : ps b (pairDir b) = pairs b := by
      simpa only [Nat.mul_one, ps_const] using repeat_dir b (fun _ => 1)
    rw [hh]
    grind

variable (L : List (Box d))

private theorem correction_sum (P Q p : Nat) :
    tr b (fun i j k => walk P Q b (correction L b i j k p)) =
    3*pairs b*(p*walk P Q b (fun c => ps b (good L c))) := by
  have e (c : Window d) :
      tr b (fun i j k => correction L b i j k p c) = 3*pairs b*(p*ps b (good L c)) :=
    diag_total b (good L c) p
  have h := congrArg (walk P Q b) (funext e)
  simpa only [tr, walk_mul, walk_ps] using h

theorem averaged_diag (P Q : Nat) (hp : 0 < pairs b) :
    walk P Q b (fun c => 30*(ps b (good L c))^2 + 5*ps b (good L c)) ≤
    walk P Q b (fun c => 19*(pairs b*ps b (good L c)) + 20*sq b (rectangle L b c)) := by
  have h := ps_mono b (fun i => ps_mono b (fun j => ps_mono b (fun k => cube_diag L b i j k P Q)))
  have ht := walk_mono P Q b (fun c _ => strip_flags b L c)
  have h₅ := correction_sum b L P Q 5
  have h₁₀ := correction_sum b L P Q 10
  simp only [walk_add,ps_plus] at h
  rw [walk_add, walk_add, walk_mul P Q b (3*pairs b), walk_mul P Q b (3*pairs b)] at ht
  simp only [tr, walk_ps] at ht h₅ h₁₀
  rw [h₅,h₁₀] at h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3*pairs b by omega)
  conv => lhs; rw [walk_add,walk_mul _ _ _ 5,walk_ps]
  grind

end Flag
variable (L : List (Box d))

theorem flag_diag (P Q : Nat) (hb : b ∈ L) :
    walk P Q b (fun c => 30*(goodN L c)^2 + 5*goodN L c) ≤
    walk P Q b (fun c => 19*(pairs b*goodN L c) + 20*allSquares b L c) := by
  have e (c : Window d) (hc : vol c b = 1) : goodN L c = ps b (good L c) := by
    unfold goodN ps
    apply congrArg sumI; funext i
    have := good_pair b c i (List.mem_filter.mpr ⟨hb,decide_eq_true hc⟩)
    unfold pairDir at *
    cases h : axis b i <;> simp [h,isPair] at * <;> omega
  have hr (c : Window d) : sq b (rectangle L b c) ≤ allSquares b L c := by
    unfold sq allSquares
    apply Nat.le_trans (ps_le b _)
    apply sumI_mono; intro i; exact ps_le b _
  by_cases hz : pairs b = 0
  · apply walk_mono
    intro c hc
    have hp : ps b (good L c) ≤ pairs b * 1 := by
      rw [← ps_const]; exact ps_mono b fun i => Nat.le_of_lt_succ (good_bit L c i)
    rw [e c hc, show ps b (good L c) = 0 by omega]
    simp

  have ht := Flag.averaged_diag b L P Q (Nat.pos_of_ne_zero hz)
  apply Nat.le_trans (walk_mono P Q b (f := fun c => 30*(goodN L c)^2 + 5*goodN L c)
    (g := fun c => 30*(ps b (good L c))^2 + 5*ps b (good L c)) (fun c hc => Nat.le_of_eq (by rw [e c hc])))
  apply Nat.le_trans ht
  apply walk_mono
  intro c hc
  rw [e c hc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (hr c)) _

end Ternary.Chart.Cube
