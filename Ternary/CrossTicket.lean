import Ternary.CrossRebate
import Ternary.Orbit

namespace Ternary.Active.Refine.Foot.Offset.Free.Cross
open Lower Chart SupportCode Carrier Dual
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {b c : Box d}
  {p : Pair d} {C : List (Pair d)}

/-- In units of a quarter of the reserve. On an axis we pay the
opposite mark on the same edge, not all the adjacent requests. -/
def Thin (L : List (Box d)) (x : Window d) :=
  count L x = 2 ∧ ∃ e ∈ atPoint L x, pairs e = 2

noncomputable def ticket (L : List (Box d)) (b : Box d) (x : Window d) :=
  if deg L x = 1 ∧ 2 ≤ pairs b then 2
  else if deg L x = 2 ∧ 3 ≤ pairs b then (if Thin L x then 1 else 2) else 0

noncomputable def give (L : List (Box d)) (b : Box d) (x : Window d) :=
  deg L x * ticket L b x

noncomputable def get (L : List (Box d)) (b : Box d) (x : Window d) :=
  sumI (fun i => bit L x i * ticket L b (flip b x i))

theorem transferred (m : b ∈ L) :
    walk 1 1 b (get L b) = walk 1 1 b (give L b) := by
  have step (i : Fin d) :
      walk 1 1 b (fun y => bit L y i * ticket L b (flip b y i)) =
        walk 1 1 b (fun y => bit L y i * ticket L b y) := by
    rw [←walk_flip 1 1 b i (fun y => bit L y i * ticket L b y)]
    unfold walk; apply congrArg (census 1 1); funext y
    by_cases q : vol y b = 1
    · have a := Carrier.marked.mpr (show b ∈ L ∧ oddHit y b = 1 from
        ⟨m,by rw [oddHit,q]⟩)
      simp only [stable a]
    simp [q]
  have eq (y : Window d) : give L b y = sumI (fun i => bit L y i * ticket L b y) := by
    unfold give deg
    simp only [Nat.mul_comm _ (ticket L b y),sumI_mul]
  unfold get
  rw [funext eq,walk_axes,walk_axes]
  exact congrArg sumI (funext step)

private theorem full (cov : Double L) (a : b ∈ atPoint L x) (g : c ∈ atPoint L x)
    (p : bit L x i ≠ 0) (k : 3 ≤ pairs b) (h : 3 ≤ deg L (flip c x i)) :
    ¬ Thin L (flip b x i) := by
  rintro ⟨n,t,m,l⟩
  obtain ⟨e,v,_,r,s⟩ := common_third cov a g p
  have := physical cov s
  obtain u|u := Chart.two_entries (show (atPoint L (flip b x i)).length = 2 by
    rw [point_size,n]) r (move a i) v
  all_goals simp only [u,List.mem_cons,List.not_mem_nil,or_false] at m; rcases m with rfl|rfl <;> omega

private theorem positive (m : b ∈ atPoint L x) (p : bit L x i ≠ 0) :
    1 ≤ deg L (flip b x i) := by
  apply Nat.le_trans _ (sumI_ge _ i)
  rw [stable m]; omega

private theorem low (h : deg L x = 1) (k : 2 ≤ pairs b) :
    ticket L b x = 2 := by simp [ticket,h,k]

private theorem mid (h : deg L x = 2) (k : 3 ≤ pairs b) :
    1 ≤ ticket L b x ∧ (¬ Thin L x → ticket L b x = 2) := by
  simp [ticket,h,k]; split <;> simp_all

theorem ordinary (cov : Double L) (a : b ∈ atPoint L x) (g : c ∈ atPoint L x)
    (z : bit L x i ≠ 0) (kb : 3 ≤ pairs b) (kc : 3 ≤ pairs c)
    (p : deg L (flip b x i) ≤ 2 ∨ deg L (flip c x i) ≤ 2) :
    2 ≤ ticket L b (flip b x i) + ticket L c (flip c x i) := by
  have u := positive a z; have v := positive g z
  by_cases hb : deg L (flip b x i) = 1
  · have := low hb (show 2 ≤ pairs b by omega); omega
  by_cases hc : deg L (flip c x i) = 1
  · have := low hc (show 2 ≤ pairs c by omega); omega
  by_cases w : deg L (flip b x i) = 2
  · have f := mid w kb
    by_cases s : deg L (flip c x i) = 2
    · have := mid s kc; omega
    have := f.2 (full cov a g z kb (by omega)); omega
  have f := mid (show deg L (flip c x i) = 2 by omega) kc
  have := f.2 (full cov g a z kc (by omega)); omega

theorem receipt (cov : Double L) (q : atPoint L x = [b,c])
    (h : (deg L x = 2 ∧ pairs b = 2 ∧ pairs c = 2) ∨
      (3 ≤ deg L x ∧ pairs b + pairs c ≤ deg L x + 4)) :
    2 * deg L x ≤ get L b x + get L c x := by
  have a : b ∈ atPoint L x := by simp [q]
  have g : c ∈ atPoint L x := by simp [q]
  have p := physical cov a; have e := physical cov g
  unfold deg get
  rw [←sumI_mul,←sumI_add]
  apply sumI_mono
  intro i
  by_cases z : bit L x i = 0
  · simp [z]
  rw [←Nat.mul_add,Nat.mul_comm 2]
  apply Nat.mul_le_mul_left
  have j := three_slots cov q z
  have u := positive a z; have v := positive g z
  by_cases hb : deg L (flip b x i) = 1
  · have := low hb (show 2 ≤ pairs b by omega); omega
  by_cases hc : deg L (flip c x i) = 1
  · have := low hc (show 2 ≤ pairs c by omega); omega
  have kb : 3 ≤ pairs b := by omega
  have kc : 3 ≤ pairs c := by omega
  by_cases w : deg L (flip b x i) = 2
  · have f := mid w kb
    by_cases s : deg L (flip c x i) = 2
    · have := mid s kc; omega
    have := f.2 (full cov a g z kb (by omega)); omega
  have f := mid (show deg L (flip c x i) = 2 by omega) kc
  have := f.2 (full cov g a z kc (by omega)); omega

end Ternary.Active.Refine.Foot.Offset.Free.Cross
