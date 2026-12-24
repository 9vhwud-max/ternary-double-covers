import Ternary.PipitBase

/-! Point sums and single-box volume in mixed instances. -/
namespace Ternary.Pipit
open Lower Chart FiberPair Junco Tilia Oriole
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J K E H : Ax} {L A B : Fam} {M N : Cargo} {i : Nat} {x y t : W} {b : Crate}

theorem weight_le {f g : W → Nat} (I : Ax) (h : ∀ t, f t ≤ g t) :
    FiberPair.weight I f ≤ FiberPair.weight I g := by
  suffices ∀ t, censusOn I f t ≤ censusOn I g t from this _
  induction I with
  | nil => exact h
  | cons i I ih =>
    intro w
    simp only [censusOn,sum3]
    exact Nat.add_le_add (Nat.add_le_add (ih _) (ih _)) (ih _)

theorem weight_sum {α : Type} (I : Ax) (S : List α) (f : W → α → Nat) :
    FiberPair.weight I (fun x => total S (f x)) =
      total S (fun b => FiberPair.weight I (fun x => f x b)) := by
  induction S with
  | nil => simp [FiberPair.weight,Oriole.constant]
  | cons _ _ ih => simp only [total_cons,wt_add,ih]

theorem lit_put (hn : i ∉ I) (u : Z) : lit I b (FiberPair.put t i u) = lit I b t := by
  induction I with
  | nil => rfl
  | cons k I ih =>
    simp only [List.mem_cons,not_or] at hn
    have e : FiberPair.put t i u k = t k := ite_eq_right hn.1
    simp only [lit,e,ih hn.2]

theorem sum_lit (d : I.Nodup) (b : Crate) :
    FiberPair.weight I (lit I b) = bulk I b := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    obtain ⟨hn,nd⟩ := List.nodup_cons.mp d
    have eq (u : Z) :
        FiberPair.weight I (fun x => lit (i::I) b (FiberPair.put x i u)) =
        (b i).hit u * bulk I b := by
      rw [←ih nd,←wt_scale]
      apply congrArg (FiberPair.weight I);funext w
      simp only [lit,show FiberPair.put w i u i = u from ite_eq_left rfl,lit_put hn]
    have e : ∀ s : Side, sum3 s.hit = span s := by
      intro s; cases s <;> rename_i v <;> revert v <;> decide +kernel
    rw [wt_cons _ _ hn,bulk]
    simp only [sum3,eq,←Nat.add_mul]
    exact congrArg (fun x => x * bulk I b) (e (b i))

theorem sum_visits (d : I.Nodup) (M : Cargo) :
    FiberPair.weight I (visits I M) = total M (bulk I) := by
  rw [show visits I M = fun t => total M (fun b => lit I b t) from rfl,
    weight_sum I M (fun x b => lit I b x)]
  simp only [sum_lit d]

theorem Fits.volume (h : Fits I L M) (d : I.Nodup) :
    2^I.length * L.length + 2 * total M (bulk I) = 2 * 3^I.length := by
  have u := congrArg (FiberPair.weight I) (funext h)
  rw [wt_add,wt_scale,wt_freq I d,sum_visits d] at u
  rw [u];exact Oriole.constant _ _ _

end Ternary.Pipit
