import Ternary.RobinchatSeparate

/-! Two distinct labels require at least two groups in every even assignment. -/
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

def Many (L : List (Box d)) := ¬ ∃ e : Sheet d, ∀ b∈L, Matches e b

theorem many_ne (h : Many L) : L≠[] := by
  rintro rfl
  exact h ⟨wide _,by simp⟩

theorem one_pos (h : Many L) : Greylag.live L=1 := by
  simp [Greylag.live,many_ne h]

theorem from_drawn (hp : L.Perm A.flatten) (hd : Drawn A T) : Uses L T := by
  intro b hb
  obtain ⟨C,hc,ht⟩ := List.mem_flatten.mp (hp.mem_iff.mp hb)
  obtain ⟨e,he,hg⟩ := hd C hc (List.ne_nil_of_mem ht)
  exact ⟨_,he,hg _ ht⟩

theorem split_cost (hm : Many L) (hd : Uses L T) : 2≤T.length := by
  cases T with
  | nil =>
    obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil _ (many_ne hm)
    obtain ⟨_,he,_⟩ := hd _ hb
    cases he
  | cons e T =>
    cases T with
    | nil =>
      apply False.elim
      apply hm
      refine ⟨e,?_⟩
      intro b hb
      obtain ⟨t,ht,hf⟩ := hd _ hb
      rwa [List.mem_singleton.mp ht] at hf
    | cons f T => simp

theorem group_debit (hp : L.Perm A.flatten) (hd : Drawn A T)
    (hm : Many L) : 2≤groups A := by
  obtain ⟨W,hw,hn⟩ := Roller.collect (C:=T) (A:=A) hd
  exact Nat.le_trans (split_cost hm (from_drawn hp hw)) hn

theorem one_cost (hs : Even L) (hu : Unique L) (hd : Uses L T)
    (ht : Filled [L] M []) (hk : T.length≤4) (hm : Many L) :
    2^d+2≤L.length+M.length := by
  obtain ⟨A,hp,hg,hk',_⟩ := organised hs hu hd
  have he := four_budget d (x:=0) hg hk' (passes hp hg ht) (by simpa using hk)
    (by simp [Enough])
  have hh := group_debit hp hk' hm
  have hl := hp.length_eq
  rw [flatten_count] at hl
  unfold Price size at he
  rw [List.length_nil] at he
  omega

end Ternary.Pomarine
