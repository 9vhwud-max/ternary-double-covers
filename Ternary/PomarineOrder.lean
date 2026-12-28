import Ternary.PomarineGain

/-! Putting every singleton of a common label before its pair positions. -/
namespace Ternary.Pomarine
open Lower Chart
set_option maxHeartbeats 2690000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Coot Sungrebe Sparrowhawk Robinchat
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}
variable {x y : Nat} {e f : Sheet d}
variable {b c : Box d}
open scoped Classical

theorem pair_iff (a : Box (d+1)) :
    AllPair a ↔ isPair a.1=1 ∧ AllPair a.2 := by
  obtain ⟨s,b⟩ := a
  cases s <;> simp [AllPair,isPair]

theorem push_free {s : Side} (hs : isPair s=1) (b : Box d) :
    (AllPair ((last d).box (s,b)) ↔ AllPair b) ∧
    (Stair b → Stair ((last d).box (s,b))) := by
  induction d with
  | zero =>
    obtain ⟨⟩ := b
    have h : AllPair (d:=1) (s,()) := (pair_iff _).mpr ⟨hs,trivial⟩
    exact ⟨iff_of_true h trivial,fun _ => pure_stair h⟩
  | succ d ih =>
    obtain ⟨t,b⟩ := b
    have ⟨ha,hb⟩ := ih b
    change (AllPair (d:=d+2) (t,(last d).box (s,b)) ↔ _) ∧
      (_ → Stair (j:=d+2) (t,(last d).box (s,b)))
    refine ⟨?_,fun h => ⟨hb h.1,fun hi => ha.mpr (h.2 hi)⟩⟩
    exact (pair_iff (d:=d+1) (t,(last d).box (s,b))).trans
      ((and_congr Iff.rfl ha).trans (pair_iff (d:=d) (t,b)).symm)

theorem rank_one (e : Sheet d) :
    ∃ r : Motion d, ∀ b, Matches e b →
      Stair (r.box b) ∧ (AllPair (r.box b) ↔ AllPair b) := by
  induction d with
  | zero => exact ⟨still _,fun _ _ => ⟨trivial,Iff.rfl⟩⟩
  | succ d ih =>
    obtain ⟨r,hr⟩ := ih e.2
    by_cases h : admits none e.1=1
    · refine ⟨behind r,?_⟩
      intro b hb
      obtain ⟨i,hi⟩ := pinned h
      have hs : b.1=.one i := by simpa [hi] using hb.1
      have hp : isPair b.1≠1 := by simp [hs,isPair]
      have ht := (hr b.2 hb.2).1
      refine ⟨⟨ht,fun he => False.elim (hp he)⟩,?_⟩
      rw [pair_iff,pair_iff b]
      simp [behind,hp]
    refine ⟨thenDo (behind r) (last d),?_⟩
    intro b hb
    have hs : isPair b.1=1 := by
      cases he : b.1 with
      | omitOne i => rfl
      | one i => exact False.elim (h (marked_head hb (by rw [he];exact star_one i)))
    obtain ⟨ht,ha⟩ := hr _ hb.2
    obtain ⟨hg,hp⟩ := push_free hs (r.box b.2)
    exact ⟨hp ht,hg.trans (ha.trans (by rw [pair_iff b];simp [hs]))⟩

end Ternary.Pomarine
