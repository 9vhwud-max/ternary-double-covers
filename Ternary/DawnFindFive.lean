import Ternary.DawnFindBudget
namespace Ternary.DawnFind
open Lower CometCore Chart
set_option maxHeartbeats 2000000

variable {d : Nat} {A : List (Box d)} {w : Box d}

private theorem fiveBlocked (p : PrimeList A) (n : A.length = 5)
    (e : ∀ t, tally (w::A) t % 2 = 0) (i : Fin d) (F R : List (Box d))
    (s : (w::A).Perm (F ++ R)) (y : vanishes F i)
    (u : useful (F.map (heads i)) = true) : False := by
  have k := s.length_eq
  rw [List.length_append,List.length_cons,n] at k
  match F with
  | [] => contradiction
  | [a] =>
    obtain ⟨t,h⟩ := attained a
    have q := y t
    change tail a t i % 2 = 0 at q
    have := tailBit a t i
    rw [extract a t i,show tail a t i = 0 by omega,Nat.mul_zero] at h
    contradiction
  | [a,b] =>
    apply noPair p e [a,b] R (by simp) (by simp at k;omega) s
    apply two a b i y
    simpa [useful,heads] using u
  | [a,b,c] =>
    obtain ⟨x,y,z,hx,hp⟩ := reorder i a b c y (by simpa [useful,heads] using u)
    exact noPair p e [x,y] (z::R) (by simp) (by simp at k;rw [List.length_cons];omega)
      (s.trans (hx.append_right R)) hp
  | _::_::_::_::_ => contradiction

theorem classify (h : Rooted A [w]) (n : A.length = 5) (p : PrimeList A)
    (bad : ¬ Safe A) (i : Fin d) :
    allowed (heads i w) (A.map (heads i)) = true := by
  obtain ⟨M,t,a⟩ := sixTable (heads i w) (heads i) A n
  have e (x) : tally (w::A) x % 2 = 0 := by
    have y := h.odd x
    simp [tally] at y ⊢;omega
  unfold checkSix at a
  rw [Bool.or_eq_true,Bool.or_eq_true] at a
  rcases a with ((r|r)|r)
  · obtain ⟨j,_,g⟩ := List.any_eq_true.mp r
    have o : ∀ x, tally (w::M) x % 2 = 0 := by intro x;rw [permTally (t.cons w)];exact e x
    change useful (((w::M).map (heads i)).filter (focus j)) = true at g
    rw [List.filter_map] at g
    exact False.elim (fiveBlocked p n e i _ _
      ((t.symm.cons w).trans (List.filter_append_perm _ _).symm) (visible _ i j o) g)
  · have q := t.map (heads i)
    unfold allowed at r ⊢
    rw [Bool.or_eq_true] at r ⊢
    rcases r with m|m
    · exact Or.inl (List.all_eq_true.mpr fun x y => List.all_eq_true.mp m x (q.mem_iff.mpr y))
    · right
      have z := q.symm.cons (heads i w)
      unfold model at m ⊢
      simp only [Bool.or_eq_true,decide_eq_true_eq] at m ⊢
      rcases m with ((u|u)|u)|u
      · exact Or.inl (Or.inl (Or.inl (z.trans u)))
      · exact Or.inl (Or.inl (Or.inr (z.trans u)))
      · exact Or.inl (Or.inr (z.trans u))
      · exact Or.inr (z.trans u)
  · have hh : Rooted M [w] := by
      refine ⟨h.width,fun x => ?_,fun x => ?_⟩
      · rw [permTally t]; exact h.hits x
      · rw [permTally t]; exact h.odd x
    have y := cheap hh (t.length_eq.trans n) i r
    unfold Safe CometCore.bill load inner at y
    rw [funext (permTally t),t.length_eq] at y
    exact False.elim (bad y)

theorem patterns (h : Obstruction A [w]) (n : A.length = 5) (i : Fin d) :
    allowed (heads i w) (A.map (heads i)) = true :=
  classify h.1 n h.2.2.1 h.2.2.2.2.1 i

end Ternary.DawnFind
