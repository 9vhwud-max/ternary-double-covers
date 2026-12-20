import Ternary.AdaptFork
import Ternary.RealMixedOrder
import Ternary.MixedFiberProfile

/-! A blocked ticket with zero payment, and the exact form of
admissible cuts on the 183-box completion. -/
namespace Ternary.Active.Refine.Cascade.Adapt.Example
open Chart Lower Outer Foot.Mixed
open scoped Classical
variable {d : Nat} {L : List (Box d)} {A : Fin d → Prop} {i : Fin d} {x : Window d}

private theorem dry (a : Y L A x = 1) (z : count L x = 0) : bank L A x = 0 := by
  have off (j) : ¬ Live L A j x :=
    fun h => Y_eq.mp a ⟨j,h.1.1,h.1.2.1⟩
  have e (j) : gain L A x j = 0 := by simp [gain,credit,owner,Outer.bit,off j]
  simp [bank,bonus,Outer.reserve,z,funext e,sumI_zero]

private theorem spent (z : count L x = 2) (l : Live L A i x) : bank L A x = 0 := by
  have e (j) : gain L A x j = 0 := by simp [gain,credit,owner,emptyAt,z]
  have m : degree L A x ≠ 0 := Nat.ne_of_gt (bounds l).1
  simp [bank,Y,here l,bonus,Outer.reserve,z,m,funext e,sumI_zero]

/-- Converse to the crossing obstruction at a lone hole. -/
theorem zero_ticket (away : ¬A i) (z : count L x = 0)
    (o : field L i x % 2 = 1) (single : ∀ j, field L j x % 2 = 1 → j = i)
    (row : ∀ u, put x i u = x ∨ (count L (put x i u) = 2 ∧ ∃ j, Live L A j (put x i u))) :
    ticket L A i x = 1 ∧ paid (ticket L A) (bank L A) x = 0 ∧ stuck L A x = 1 := by
  have a : Y L A x = 1 := by
    apply Y_eq.mpr
    rintro ⟨j,b,p⟩
    exact away (single j p ▸ b)
  have m : First L (fun j => ¬A j) i x := ⟨away,o,fun j _ p => by rw [single j p]; exact Nat.le_refl _⟩
  have t : ticket L A i x = 1 := by simp [ticket,owner,a,emptyAt,z,Outer.bit,at_hole m z]
  have e (u) : bank L A (put x i u) = 0 := by
    rcases row u with h|⟨p,j,l⟩
    · rw [h]; exact dry a z
    exact spent p l
  have q (j) : ticket L A j x * allAt j (bank L A) x = 0 := by
    by_cases b : j=i
    · subst j; simp [allAt,sum4,sum3,e]
    have n : ¬ Live L (fun k => ¬A k) j x := fun p => b (single j p.1.2.1)
    simp [ticket,owner,Outer.bit,n]
  have v : paid (ticket L A) (bank L A) x = 0 := by rw [paid,funext q,sumI_zero]
  exact ⟨t,v,by simp [stuck,v,need,a,z,emptyAt]⟩

theorem size_tail (j : Fin 5) : sumI (component realCover j.succ) = 5 := by
  have r (k : Fin 5) : component realCover j.succ k.succ = 1 :=
    ite_eq_left (same_component (realRank j k))
  have m := realFive j.succ
  rw [sumI,funext r] at m ⊢
  change component realCover j.succ 0 + 5 ≤ 5 at m
  change component realCover j.succ 0 + 5 = 5
  omega

def except (j : Fin 5) (s : Fin 6) := s ≠ j.succ

theorem valid (j : Fin 5) : Cut41 realCover (except j) := by
  constructor
  · intro u _
    cases u using Fin.cases with
    | zero =>
      have e (k : Fin 5) : band realCover (except j) 0 k.succ = 0 := by
        have m : ¬ (Path realCover 0 k.succ ∧ Path realCover k.succ 0) := by
          rintro ⟨a,_⟩
          have p {u v : Fin 6} (h : Path realCover u v) : rank realCover u ≤ rank realCover v := by
            induction h with
            | nil => exact Nat.le_refl _
            | step _ r ih => exact Nat.le_trans ih (ordered _ _ r)
          exact Nat.not_le_of_lt (realStrict k) (p a)
        simp [band,component,m]
      have s : band realCover (except j) 0 0 ≤ 1 := by
        unfold band component; split <;> simp [Path.nil]
      rw [sumI,funext e,sumI_zero]; omega
    | succ u =>
      have r (k) : band realCover (except j) u.succ k + (if k=j.succ then 1 else 0)
          ≤ component realCover u.succ k := by
        by_cases p : k=j.succ
        · subst k; simp [band,except,component,same_component (realRank u j)]
        simp [band,except,p]
      have s := sumI_mono r
      rw [sumI_add,sumI_delta,size_tail] at s
      omega
  intro u _
  have r (k) : band realCover (fun l => ¬ except j l) u k ≤ (if k=j.succ then 1 else 0) := by
    by_cases p : k=j.succ
    · simp [band,except,p,component]; split <;> decide
    simp [band,except,p]
  have s := sumI_mono r
  rwa [sumI_delta] at s

variable {E : Fin 6 → Prop}

theorem missing (c : Cut41 realCover E) : ∃ i : Fin 5, ¬E i.succ := by
  apply Classical.byContradiction
  intro h
  have p (i : Fin 5) : E i.succ := Classical.byContradiction (fun n => h ⟨i,n⟩)
  let j : Fin 5 := 0
  have q (k : Fin 5) : band realCover E j.succ k.succ = 1 := by
    simp [band,p,component,same_component (realRank j k)]
  have s := c.1 j.succ (p j)
  rw [sumI,funext q] at s
  change band realCover E j.succ 0 + 5 ≤ 4 at s
  omega

theorem retained (c : Cut41 realCover E) {j : Fin 5} (o : ¬E j.succ)
    (k : Fin 5) (ne : k ≠ j) : E k.succ := by
  apply Classical.byContradiction
  intro n
  have r (s : Fin 6) : (if s=j.succ then 1 else 0) + (if s=k.succ then 1 else 0)
      ≤ band realCover (fun t => ¬E t) j.succ s := by
    by_cases a : s=j.succ
    · subst s; simp [band,component,Path.nil,o,Ne.symm ne]
    by_cases b : s=k.succ
    · subst s; simp [band,component,same_component (realRank j k),n,ne]
    simp [a,b]
  have t := sumI_mono r
  rw [sumI_add,sumI_delta,sumI_delta] at t
  have m := c.2 _ o
  omega

end Ternary.Active.Refine.Cascade.Adapt.Example
