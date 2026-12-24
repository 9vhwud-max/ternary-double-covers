import Ternary.MatchPairs

/-! Finite sums over occurrences and axes, with multiplicities. -/
namespace Ternary.Sora
open Lower Chart Joint
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

abbrev Z := Fin 3
variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {f : Fin d → Fin d}

variable {α : Type}

theorem term {A : List α} {b : α} (hb : b ∈ A) (F : α → Nat) : F b ≤ total A F := by
  induction A with
  | nil => contradiction
  | cons a A ih =>
    rw [total_cons]
    rcases List.mem_cons.mp hb with rfl|ht
    · omega
    · have := ih ht; omega

theorem same {A : List α} {F G : α → Nat} (h : ∀ b ∈ A, F b = G b) :
    total A F = total A G :=
  Nat.le_antisymm (total_le A _ _ (fun b hb => by rw [h b hb]; exact Nat.le_refl _))
    (total_le A _ _ (fun b hb => by rw [h b hb]; exact Nat.le_refl _))

theorem vanish {A : List α} {F : α → Nat} (h : ∀ b ∈ A, F b = 0) : total A F = 0 :=
  (same (G := fun _ => 0) h).trans (by simp [total_const])

theorem flawless {A : List α} {F G : α → Nat} (h : ∀ b ∈ A, F b ≤ G b)
    (e : total A F = total A G) {b : α} (hb : b ∈ A) : F b = G b := by
  have t := term hb (fun a => G a - F a)
  have r : total A (fun a => G a - F a) + total A F = total A G := by
    rw [← total_plus]
    exact same (fun a ha => Nat.sub_add_cancel (h a ha))
  have := h b hb
  omega

theorem three (a : Z) : a = 0 ∨ a = 1 ∨ a = 2 := by revert a; decide +kernel

theorem other (a : Z) : ∃ b c : Z, b ≠ a ∧ c ≠ a ∧ b ≠ c := by
  revert a; decide +kernel

theorem perm3 (p : Z → Nat) {a b c : Z} (ba : b ≠ a) (ca : c ≠ a) (bc : b ≠ c) :
    sum3 p = p a + p b + p c := by
  rcases three a with rfl|rfl|rfl <;> rcases three b with rfl|rfl|rfl <;>
    rcases three c with rfl|rfl|rfl <;> try contradiction
  all_goals unfold sum3 <;> omega

theorem sum3ge (p : Z → Nat) (v : Z) : p v ≤ sum3 p := by
  rcases three v with rfl|rfl|rfl <;> unfold sum3 <;> omega

theorem sum3tot (A : List α) (F : Z → α → Nat) :
    sum3 (fun v => total A (F v)) = total A (fun b => sum3 (fun v => F v b)) := by
  simp only [sum3,total_plus]

theorem transpose {m : Nat} (a : Fin d → Fin m → Nat) :
    sumI (fun i => sumI (a i)) = sumI (fun j => sumI (fun i => a i j)) := by
  induction d with
  | zero => simp [sumI,sumI_zero]
  | succ d ih =>
    rw [sumI,ih (fun i => a i.succ)]
    conv => rhs; arg 1; ext j; rw [sumI]
    rw [sumI_add]

theorem without (g : Fin d → Nat) (i : Fin d) :
    sumI (fun j => if j = i then 0 else g j) + g i = sumI g := by
  have e : (fun j => (if j = i then 0 else g j) + g i * (if j = i then 1 else 0)) = g := by
    funext j; by_cases h : j=i <;> simp [h]
  have t := congrArg sumI e
  rwa [sumI_add,sumI_mul,sumI_delta,Nat.mul_one] at t

theorem without2 (g : Fin d → Nat) (h : i ≠ k) :
    sumI (fun j => if j = i ∨ j = k then 0 else g j) + g i + g k = sumI g := by
  have p := without (fun j => if j=k then 0 else g j) i
  simp only [h,ite_false] at p
  have e : (fun j => if j = i ∨ j = k then 0 else g j) =
      (fun j => if j = i then 0 else if j = k then 0 else g j) := by
    funext j; by_cases u : j=i <;> simp [u]
  rw [e,p,without]

theorem two_terms {g : Fin d → Nat} (h : i ≠ k) (a : ∀ j, j ≠ i → j ≠ k → g j = 0) :
    sumI g = g i + g k := by
  have e : (fun j => if j = i ∨ j = k then 0 else g j) = fun _ => 0 := by
    funext j; split
    · rfl
    · exact a j (by grind) (by grind)
  have u := without2 g h
  rw [e,sumI_zero] at u; omega

theorem sum_two_le (g : Fin d → Nat) (h : i ≠ k) : g i + g k ≤ sumI g := by
  have := without2 g h; omega

theorem sum_three_le (g : Fin d → Nat) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    g i + g j + g k ≤ sumI g := by
  have t := sumI_ge (fun l => if l=i ∨ l=j then 0 else g l) k
  simp only [ik.symm,jk.symm, or_self,ite_false] at t
  have := without2 g ij; omega

abbrev wide (b : Box d) (i : Fin d) := isPair (axis b i)
abbrev touch (b : Box d) (i : Fin d) (v : Z) := (axis b i).hit v

theorem wide_bit (b : Box d) (i : Fin d) : wide b i = 0 ∨ wide b i = 1 := by
  unfold wide; cases axis b i <;> simp [isPair]

theorem hit_bit (b : Box d) (i : Fin d) (v : Z) : touch b i v = 0 ∨ touch b i v = 1 := by
  unfold touch; cases axis b i <;> simp [Side.hit] <;> grind

theorem wide2 (b : Box d) (h : i ≠ k) : wide b i + wide b k ≤ pairs b := by
  rw [← sumI_pairs]; exact sum_two_le (wide b) h

theorem wide3 (b : Box d) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    wide b i + wide b j + wide b k ≤ pairs b := by
  rw [← sumI_pairs]; exact sum_three_le (wide b) ij ik jk

end Ternary.Sora
