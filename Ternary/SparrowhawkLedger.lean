import Ternary.SparrowhawkPartition

/-! The unrestricted decomposition gives the four- and five-template prices without presupposing even groups. -/
namespace Ternary.Sparrowhawk
open Lower Chart
set_option maxHeartbeats 2670000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Coot Sungrebe
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}
variable {x y : Nat} {e f : Sheet d}
variable {b c : Box d}
open scoped Classical

theorem unique_price (hs : Even L) (hu : Unique L) (hd : Uses L T) (ht : Filled [L] M R)
    (hh : T.length+R.length≤4) (he : Enough T.length R x) :
    Price [L] M R x := by
  obtain ⟨A,hp,hg,hk,_⟩ := organised hs hu hd
  have hr := four_budget d (x:=x) hg hk (passes hp hg ht) (by simpa using hh)
    (by simpa using he)
  have ha := active_group hp
  have hq := hp.length_eq
  rw [flatten_count] at hq
  unfold Price at hr ⊢
  simp [groups,Greylag.size] at ha hr ⊢
  simp [total] at hq ha hr ⊢
  omega

theorem physical_groups (h : DawnMix.Mixed L M) (hu : Unique L) (hd : Uses L T) :
    ∃ A : List (List (Box d)), L.Perm A.flatten ∧ Solid A ∧ Drawn A (T.map widen) ∧
      (∀ C∈A, OneLabel C) ∧
      (T.length≤4 → 2^d+A.length≤L.length+M.length) ∧
      (T.length≤5 → 2^d+A.length≤L.length+M.length+3) := by
  obtain ⟨A,hp,hs,ht,he⟩ := organised (even (mixed_even h)) hu hd
  have hm : DawnMix.Mixed A.flatten M := by
    intro z
    rw [←Rosefinch.perm_hit hp]
    exact h z
  have hz : groups A=A.length := by
    unfold groups
    refine Eq.trans ?_ (Eq.trans (total_const A 1) (Nat.one_mul A.length))
    unfold total; apply congrArg List.sum
    apply List.map_congr_left
    exact fun C hc => by simp [Greylag.live,(he C hc).1]
  refine ⟨A,hp,hs,ht,he,?_,?_⟩
  · intro ht'
    have hh := Roller.four_templates (C:=T.map widen) hm hs ht (by simpa using ht')
    rwa [hz,←hp.length_eq] at hh
  intro ht'
  have hh := Roller.five_templates (C:=T.map widen) hm hs ht (by simpa using ht')
  rwa [hz,←hp.length_eq] at hh

end Ternary.Sparrowhawk
