import Ternary.EmberAxisFill

/-! Correct even and odd defects at arbitrary tail points. -/
namespace Ternary.EmberAxis
open Lower Chart DawnMix Cycle
open scoped Classical
set_option maxHeartbeats 1700000
variable {d : Nat}

def fee (d n : Nat) := if n < 2 then 1 else (n-2)*(d-1)
def penalty (A : Bag d) (t : Point d) := fee d (mass A t)

theorem pointEdit (A : Bag d) (x : Point d) :
    ∃ B : Bag d, price B ≤ price A + penalty A x ∧
      mass B x = 2 ∧ ∀ y, y ≠ x → mass B y = mass A y := by
  have ex : dot x x = 1 := by simp [dot]
  have ey (y) (h : y ≠ x) : dot x y = 0 := by simp [dot,h]
  generalize e : mass A x = n
  unfold penalty
  rw [e]
  induction n using Nat.strongRecOn generalizing A with
  | ind n ih =>
    by_cases z : n = 0
    · subst z
      refine ⟨⟨A.s,atom x::A.m⟩,by simp [price,fee];omega,?_,?_⟩
      · simp only [mass,tally,List.map_cons,List.sum_cons,atomHit,ex] at *;omega
      · intro y h;simp [mass,tally,atomHit,ey y h]
    by_cases z : n = 1
    · subst z
      refine ⟨⟨atom x::A.s,A.m⟩,by simp [price,fee];omega,?_,?_⟩
      · simp only [mass,tally,List.map_cons,List.sum_cons,atomHit,ex] at *;omega
      · intro y h;simp [mass,tally,atomHit,ey y h]
    by_cases z : n = 2
    · subst z;exact ⟨A,by omega,e,fun _ _ => rfl⟩
    by_cases z : n = 3
    · subst z
      obtain ⟨Q,k,w⟩ := erase A.s x (by unfold mass at e;omega)
      refine ⟨⟨Q,A.m⟩,by simp [price,fee];omega,?_,?_⟩
      · have := w x;simp only [mass] at *;omega
      · intro y h;have := w y;have := ey y h;simp only [mass];omega
    obtain ⟨C,k,w⟩ := eraseTwo A x (by omega)
    have a := w x
    obtain ⟨B,t,j,u⟩ := ih (n-2) (by omega) C (by omega)
    refine ⟨B,?_,j,?_⟩
    · rw [show fee d n = fee d (n-2) + 2*(d-1) by
        unfold fee
        have k : ¬ n < 2 := by omega
        have l : ¬ n-2 < 2 := by omega
        simp [k,l]
        exact congrArg (· * (d-1)) (show n-2=n-2-2+2 by omega) |>.trans (Nat.add_mul ..)]
      omega
    · intro y h
      rw [u y h];have := w y;have := ey y h;omega

def points : (d : Nat) → List (Point d)
  | 0 => [unitP]
  | d+1 => (points d).map (consP 0) ++ (points d).map (consP 1) ++
      (points d).map (consP 2)

private theorem inside (y : Point d) : y ∈ points d := by
  induction d with
  | zero => cases y;exact List.mem_cons_self ..
  | succ d ih =>
    obtain ⟨i,y⟩ := y
    have u := List.mem_map_of_mem (f:=consP i) (ih y)
    change consP i y ∈ points (d+1)
    rw [points,List.mem_append,List.mem_append]
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · exact Or.inl (Or.inl u)
    · exact Or.inl (Or.inr u)
    · exact Or.inr u

private theorem sumU (f : Point d → Nat) : total (points d) f = volume f := by
  induction d with
  | zero => exact Nat.add_zero _
  | succ d ih =>
    have a (i : Fin 3) : total ((points d).map (consP i)) f =
        volume (d:=d) (fun y => f (i,y)) := by
      rw [←ih];simp only [total,List.map_map];rfl
    rw [points,volume]
    have u (L M : List (Point (d+1))) : total (L++M) f = total L f + total M f := by
      simp [total]
    rw [u,u,a,a,a]

theorem paid (lo : Floor d) (A : Bag d) : 2^d ≤ price A + volume (penalty A) := by
  rw [←sumU]
  suffices ∀ X : List (Point d), (∀ y, y ∉ X → mass A y = 2) →
    2^d ≤ price A + total X (penalty A) from this _ fun y p => False.elim (p (inside y))
  intro X
  induction X generalizing A with
  | nil =>
    intro a
    have p : exactTwo A := fun y => a y (by simp)
    exact Nat.le_trans (floorPrice lo p) (Nat.le_add_right _ _)
  | cons x X ih =>
    intro a
    obtain ⟨B,k,w,e⟩ := pointEdit A x
    have t := ih B (fun y h => by
      by_cases b : y=x
      · rw [b,w]
      rw [e y b];exact a y (by simp [h,b]))
    have z : total X (penalty B) ≤ total X (penalty A) := by
      apply total_le;intro y _
      by_cases b : y=x
      · rw [b,penalty,w];simp [fee]
      rw [penalty,e y b];exact Nat.le_refl _
    rw [total_cons];omega

end Ternary.EmberAxis
