import Ternary.IbisHot

/-! Round both ends of a matched edge in the same direction; reverse the order for the second ballot. -/
namespace Ternary.Ibis
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora Myrtle

variable {d : Nat} {L : List (Box d)} {s i j k : Fin d} {o : Fin d → Z} {f : Fin d → Fin d}

def root (f : Fin d → Fin d) (i : Fin d) := min i.val (f i).val

def favor (f : Fin d → Fin d) (a : Bool) (i k : Fin d) :=
  if root f i < root f k then a else !a

noncomputable def vote (L : List (Box d)) (s : Fin d) (o : Fin d → Z)
    (f : Fin d → Fin d) (a : Bool) (i j k : Fin d) :=
  side (favor f a i k) (ticket L s o i j k) + side (!(favor f a i k)) (ticket L s o k j i)

theorem root_eq (M : Matching L s f) (i : Fin d) : root f (f i) = root f i := by
  unfold root; rw [M.1]; omega

theorem favor_not (f : Fin d → Fin d) (a : Bool) (i k : Fin d) :
    favor f (!a) i k = !(favor f a i k) := by unfold favor; split <;> rfl

theorem favor_reverse (M : Matching L s f) (ik : i ≠ k) (off : Xij L i k = 0)
    (a : Bool) : favor f a k i = !(favor f a i k) := by
  have r : f i ≠ k := by
    intro e
    have p : i ≠ s := by intro z; exact ik (((M.2.1 i).mpr z).symm.trans e)
    rw [M.2.2,ite_eq_left ⟨p,e.symm⟩] at off; contradiction
  have u : i ≠ f k := by intro e; exact r ((congrArg f e).trans (M.1 k))
  have z : f i ≠ f k := by intro e; exact ik ((M.1 i).symm.trans ((congrArg f e).trans (M.1 k)))
  have p : root f i ≠ root f k := by unfold root; omega
  unfold favor
  split <;> split <;> cases a <;> first | rfl | omega

theorem vote_end (q : Xij L i k ≠ 0) (s : Fin d) (o : Fin d → Z)
    (f : Fin d → Fin d) (a : Bool) : vote L s o f a i j k = 0 := by
  have t : Xij L k i ≠ 0 := by rwa [Xij_symm]
  simp [vote,ticket_end q,ticket_end t,side]

theorem diag (r : ¬ Distinct i j k) (L : List (Box d)) (s : Fin d) (o : Fin d → Z)
    (f : Fin d → Fin d) (a : Bool) : vote L s o f a i j k = 0 := by
  have t : ¬ Distinct k j i := by unfold Distinct at *; grind
  simp [vote,no_ticket r,no_ticket t,side]

theorem vote_rev (M : Matching L s f) (o : Fin d → Z) (a : Bool) (i j k : Fin d) :
    vote L s o f a i j k = vote L s o f a k j i := by
  by_cases r : i=k
  · subst k; rfl
  by_cases b : Xij L i k = 0
  · unfold vote; rw [favor_reverse M r b a,Bool.not_not,Nat.add_comm]
  have q : Xij L k i ≠ 0 := by rwa [Xij_symm]
  rw [vote_end b,vote_end q]

theorem vote_loose (U : Loose L i j k) (s : Fin d) (o : Fin d → Z)
    (f : Fin d → Fin d) (a : Bool) :
    vote L s o f a i j k = ticket L s o i j k := by
  unfold vote
  rw [← U.ticket_rev,U.ticket_eq]
  split <;> cases favor f a i k <;> rfl

end Ternary.Ibis
