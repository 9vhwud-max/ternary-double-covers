import Ternary.OwletFace

/-! No bid exceeds two; a bridge pins the unique doubled axis. -/
namespace Ternary.Owlet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint Gannet Nightjar
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}

theorem dot_match (r : Point d) : Root.agreement r (dot r) = d := by
  induction d with
  | zero => rfl
  | succ n ih => simp [dot,Root.agreement,ih]

theorem clean_all (h : Punctured L r) (m : Word Bool d) (i : Fin d) :
    Clear (tip r :: L) r m i := by
  intro a z e
  rcases List.mem_cons.mp z with t|t
  · rw [t];exact dot_axis _ _
  have u := (legal h m t).1
  have v := (legal h (other m i) t).1
  omega

/-- A bid of four would have to take both alternatives in every
direction of the negative root mask. -/
theorem at_most_two (k : 2 ≤ d) (h : Punctured L r) (m : Word Bool d) (z : a ∈ L) :
    bid r m a ≤ 2 := by
  have c := legal h m z
  by_cases v : 2 < bid r m a
  · have u : 2 < money r m a := by
      rw [money,ite_eq_left (h.clean a z)]
      omega
    have f (i : Fin d) := forced h.full (clean_all h m i) (List.mem_cons_of_mem _ z) u
    have g := bid_total h.full r m
    have s := zsum_member (fun a t => (legal h m t).1) z
    rw [zsum_cons] at g
    have n : bid r m (tip r) < 0 := by omega
    have j := only_one (u := a) n (fun i _ => f i) (by omega) c.2
    change Root.agreement r (dot r) = 1 at j
    rw [dot_match] at j;omega
  omega

theorem bridge_active (e : Bridge r a i) (v : 0 < bid r m a) :
    axis m i = true ∧ 2 ≤ bid r m a ∧ (a.2 = true → 4 ≤ bid r m a) := by
  unfold Bridge at e
  rw [bid_here r m i,e] at v ⊢
  cases f : axis m i
  · rw [f,(omitted _).1,Int.mul_zero] at v;omega
  rw [f,(omitted _).2] at v
  rw [(omitted _).2]
  refine ⟨rfl,by omega,?_⟩
  intro p
  rw [stub,price,ite_eq_left p] at v ⊢
  omega

theorem bridge_left (k : 2 ≤ d) (h : Punctured L r) (z : a ∈ L)
    (e : Bridge r a i) (v : 0 < bid r m a) :
    bid r m a = 2 ∧ a.2 = false := by
  have t := bridge_active e v
  have u := at_most_two k h m z
  constructor
  · omega
  cases b : a.2 with
  | false => rfl
  | true => have := t.2.2 b;omega

theorem sole (z : Root.agreement r a.1 = 0) (k : bid r m a = 2)
    (g : Bridge r a i) (u : Bridge r a j) : i = j := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    have e : a.1.1 ≠ .one r.1 := clean_iff.mp z 0
    rw [Root.agreement,ite_eq_right e] at z
    let t : Item d := (a.1.2,a.2)
    have p : bid r m a = cell r.1 a.1.1 m.1 * bid r.2 m.2 t := by
      rw [bid,raw_cons,Int.mul_left_comm];rfl
    rw [p] at k
    have c := structure_cell r.1 a.1.1
    rw [ite_eq_right e] at c
    have y : cell r.1 a.1.1 m.1 = 1 ∧ bid r.2 m.2 t = 2 ∨
        cell r.1 a.1.1 m.1 = 2 ∧ bid r.2 m.2 t = 1 := by
      have y : cell r.1 a.1.1 m.1 = 0 ∨ cell r.1 a.1.1 m.1 = 1 ∨
          cell r.1 a.1.1 m.1 = 2 := by cases m.1 <;> omega
      rcases y with y|y|y <;> rw [y] at k <;> omega
    have v (l : Fin d) (b : Bridge r.2 t l) : bid r.2 m.2 t = 2 := by
      have := (bridge_active b (show 0 < bid r.2 m.2 t by omega)).2.1
      omega
    have w (b : Bridge r a 0) : bid r.2 m.2 t = 1 := by
      have x : a.1.1 = .omitOne r.1 := b
      rw [x] at y
      have := omitted r.1
      cases s : m.1 <;> rw [s] at y <;> omega
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · have := w g;have := v _ u;omega
    · have := w u;have := v _ g;omega
    · exact congrArg Fin.succ (ih (a:=t) z (v _ g) g u)

end Ternary.Owlet
