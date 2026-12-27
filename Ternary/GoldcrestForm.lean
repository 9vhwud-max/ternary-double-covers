import Ternary.GoldcrestFixed

/-! Keep each pair of occurrences together until the coordinate of interest. -/
namespace Ternary.Goldcrest
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

theorem at_letter (a : Fin 3) (s : Side) : shows (some a) s=s.hit a := by
  rcases side01 s a with h|h <;> simp [shows,overlap,h]

theorem project_tally (B : List (Box (j+1))) (a : Fin 3) (x : Point j) :
    tally (crop (some a) B) x = tally B (a,x) := by
  induction B with
  | nil => rfl
  | cons b B ih =>
    rw [tally_head b B (a,x),crop,at_letter]
    change _ = b.1.hit a*hit b.2 x + tally B (a,x)
    rcases side01 b.1 a with e|e
    · rw [e,ite_eq_right (by decide : (0:Nat)≠1),Nat.zero_mul,Nat.zero_add,ih]
    · rw [e,ite_eq_left rfl,tally_head,ih,Nat.one_mul]

theorem project_twice (h : Twice B) (a : Fin 3) : Twice (crop (some a) B) := by
  intro x
  rw [project_tally]
  exact h _

theorem tail_meet {b c : Box (j+1)} (h : Meet b c) : Meet b.2 c.2 := by
  obtain ⟨x,hb,hc⟩ := h
  exact ⟨x.2,(hit_split hb).2,(hit_split hc).2⟩

theorem project_clique (h : AllMeet B) (a : Fin 3) : AllMeet (crop (some a) B) := by
  have hs := crop_sub (B:=B) (C:=B) (fun _ he => he) (some a)
  intro b hb c hc
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (hs hb)
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (hs hc)
  exact tail_meet (h v hv t ht)

def own : {j : Nat} → Box j → Sheet j
  | 0, _ => ()
  | _+1, b => (if isPair b.1=1 then none else some b.1, own b.2)

theorem own_match {b c : Box j} (h : AllMeet L) (ht : Twice L)
    (hb : b∈L) (hc : c∈L) : Matches (own b) c := by
  induction j with
  | zero => trivial
  | succ j ih =>
    obtain ⟨x,hx,hy⟩ := h b hb c hc
    have hb' := crop_mem hb (some x.1)
      ((at_letter x.1 b.1).trans (hit_split hx).1)
    have hc' := crop_mem hc (some x.1)
      ((at_letter x.1 c.1).trans (hit_split hy).1)
    refine ⟨?_,ih (project_clique h _) (project_twice ht _) hb' hc'⟩
    cases hs : b.1 with
    | one a => simpa [own,hs,isPair] using fixed_side h ht hb hs c hc
    | omitOne a =>
      cases hw : c.1 with
      | one t =>
        have := fixed_side h ht hc hw b hb
        rw [hs] at this
        contradiction
      | omitOne t => simp [own,hs,isPair]

def free : (j : Nat) → Sheet j
  | 0 => ()
  | j+1 => (none,free j)

theorem clique_form (h : AllMeet L) (ht : Twice L) :
    ∃ e : Sheet j, ∀ b∈L, Matches e b := by
  cases L with
  | nil => exact ⟨free j,by simp⟩
  | cons a L => exact ⟨own a,fun b hb => own_match h ht List.mem_cons_self hb⟩

end Ternary.Goldcrest
