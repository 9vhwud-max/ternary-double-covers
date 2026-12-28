import Ternary.WoodhenLit

/-! No ordinary square can link two tight directions. -/
namespace Ternary.Woodhen
open Lower Chart
set_option maxHeartbeats 2510000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Hillstar
variable {d : Nat} {A U : List (Box (d+1))}

variable {S M : List (Box (d+1+1))}

def Tight (S : List (Box (d+1))) (i : Fin (d+1)) :=
  D S 1 i=0 ∧ D S 2 i=3 ∧ ∀ v, Rigid (restrictList S i v)

theorem no_bridge (h : Mixed S M) {i j : Fin (d+1+1)} (n : i≠j)
    (a : Tight S i) (c : Tight S j)
    (b : Box (d+1+1)) (w : b∈S) (p : pairs b=2)
    (u : isPair (axis b i)=1) (v : isPair (axis b j)=1) : False := by
  obtain ⟨k,e⟩ := aside n
  obtain ⟨l,r⟩ := aside (Ne.symm n)
  obtain ⟨x,t⟩ := forward e b w p u v
  obtain ⟨z,g⟩ := (pin (letter h i x) (a.2.2 x) k).resolve_left (by omega)
  have line (y) : D (restrictList S j y) 1 l=3 := by
    have h1 := lit (letter h i x) k z g y
    have h2 := transverse S e r x y
    have h3 := c.1
    have h4 := pin (letter h j y) (c.2.2 y) l
    omega
  have f := child_cap_sum S j l
  simp only [sum3,line,r,a.1,a.2.1] at f
  omega

theorem thin (h : Mixed S M) (g : Fin (d+1+1) → Nat)
    (cap : ∀ i, g i≤1) (hg : ∀ i, 0<g i → Tight S i) :
    3*sumI g ≤ C S 2 := by
  have d0 : (fun i => 3*g i) = (fun i => D S 2 i * g i) := by
    funext i
    by_cases x : 0<g i
    · rw [(hg i x).2.1]
    · simp [Nat.eq_zero_of_not_pos x]
  rw [← sumI_mul,d0]
  have bb (b : Box (d+1+1)) (w : b ∈ S) (p : pairs b=2) :
      sumI (fun i => isPair (axis b i)*g i) ≤ 1 := by
    by_cases e : ∃ i, 0<g i ∧ isPair (axis b i)=1
    · obtain ⟨i,t,f⟩ := e
      apply Nat.le_trans _ (Nat.le_of_eq (sumI_delta i))
      apply sumI_mono
      intro j
      by_cases m : j=i
      · subst j; simpa [f] using cap i
      by_cases v : 0<g j
      · have ne : isPair (axis b j)≠1 := no_bridge h (Ne.symm m) (hg i t) (hg j v) b w p f
        cases z : axis b j <;> simp [z,isPair] at ne ⊢
      · simp [Nat.eq_zero_of_not_pos v]
    · have zz : (fun i => isPair (axis b i)*g i) = (fun _ => 0) := by
        funext i
        by_cases m : 0<g i
        · have ne : isPair (axis b i)≠1 := fun a => e ⟨i,m,a⟩
          cases z : axis b i <;> simp [z,isPair] at ne ⊢
        · simp [Nat.eq_zero_of_not_pos m]
      rw [zz,sumI_zero]; decide
  suffices aux : ∀ L : List (Box (d+1+1)), (∀ b∈L, b ∈ S) →
      sumI (fun i => D L 2 i*g i) ≤ C L 2 from aux S (fun _ u => u)
  intro L
  induction L with
  | nil => intro; simp [D,C,total,sumI_zero]
  | cons b L ih =>
    intro e
    have y := ih (fun _ u => e _ (List.mem_cons_of_mem _ u))
    unfold C D at y ⊢
    simp only [total_cons,Nat.add_mul,sumI_add]
    by_cases t : pairs b=2
    · simp only [t,ite_true]
      exact Nat.add_le_add (bb b (e _ List.mem_cons_self) t) y
    · simpa [t,sumI_zero] using y

end Ternary.Woodhen
