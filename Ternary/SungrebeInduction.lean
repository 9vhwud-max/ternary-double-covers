import Ternary.SungrebeDiverse

/-! Three separate pivot rules close the four-slot induction. -/
namespace Ternary.Sungrebe
open Lower Chart
set_option maxHeartbeats 2660000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Coot
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}
variable {x y : Nat} {e f : Sheet d}

theorem large_step (ih : Budget d) (hs : Solid V) (hd : Drawn V S) (ht : Filled V P Q)
    (h : S.length=0) (l : Q.length=4) (he : Enough S.length Q x) : Price V P Q x := by
  have hk : S.length+Q.length≤4 := by omega
  rcases he.1 l with hx|⟨hw,hx⟩
  · obtain ⟨r,U,hr,ha,hu,hm⟩ := arrange_first Q
    obtain ⟨hc,hg,hw⟩ := transported r hr hd hs ht
    have hf : Filled (move r V) (P.map r.box) U := fun w => (hw w).imp (hm w) id
    have hn : (S.map r.tag).length=0 := by simpa using h
    have hi : Price (move r V) (P.map r.box) U x := by
      by_cases hl : U.length=4
      · exact close_step ih hg hc hf (by omega) (all_four hn hl ha hx)
      exact collapse (U:=U) hg hc hf (by omega) (by omega) (fun _ h => h)
    unfold Price at hi ⊢
    rw [(accounts r V P).1,(accounts r V P).2] at hi
    omega
  rcases two_outcomes hw with ⟨r,hr,ho⟩|⟨U,hu,hm⟩
  · exact pivot hr ih hs hd ht hk (conflict (by simpa using h) (by simpa using l) ho hx)
  exact collapse hs hd ht (by omega) (by omega) hm

theorem four_budget (d : Nat) : Budget d := by
  induction d with
  | zero =>
    intro A M R T x hs _ ht _ _
    have := endpoint hs ht
    unfold Price
    rw [Nat.pow_zero]
    omega
  | succ d ih =>
    intro V P Q S x hs hd ht hk he
    by_cases hl : Q.length≤1
    · rcases reach hd with ⟨r,hr,hp⟩|hc
      · exact pivot hr ih hs hd ht hk (light (by simpa using hk) (by simpa using hl) hp)
      exact collapse (U:=Q) hs hc ht (by simp;omega) (by omega) (fun _ h => h)
    by_cases h4 : Q.length=4
    · exact large_step ih hs hd ht (by omega) h4 he
    by_cases hn : S.length+Q.length≤3
    · have hq := he.2.1
      exact collapse (U:=Q) hs hd ht hn (by omega) (fun _ h => h)
    have hx : 1≤x := by
      rcases he with ⟨_,h3,h2⟩
      by_cases h : Q.length=3
      · exact h3 h
      exact h2 (by omega) (by omega)
    rcases split_or_uniform Q with ⟨r,hr,ho⟩|hu
    · exact pivot hr ih hs hd ht hk
        (mixed_bill (by simpa using hk) (by rw [List.length_map];omega) ho hx)
    rcases together hu (by intro hz; simp [hz] at hl) with ⟨r,hr,hv,ho⟩|⟨t,hw⟩
    · exact pivot hr ih hs hd ht hk (block (by simpa using hk)
        (by rw [List.length_map];omega) (by rw [List.length_map];omega) ho hv hx)
    exact collapse hs hd ht (by rw [List.length_singleton];omega)
      (by rw [List.length_singleton];omega) hw

end Ternary.Sungrebe
