import Ternary.SparrowhawkPeel

/-! Reorganizing the filling tests across separate even label classes. -/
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

theorem organised (h : Even L) (hu : Unique L) (hl : Uses L T) :
    ∃ A : List (List (Box d)), L.Perm A.flatten ∧ Solid A ∧
      Drawn A (T.map widen) ∧ ∀ C∈A, OneLabel C := by
  obtain ⟨A,hp,hs,hh⟩ := peel h hu
  refine ⟨A,hp,hs,?_,hh⟩
  intro C hc hn
  obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil _ hn
  obtain ⟨e,he,hm⟩ := hl b (hp.mem_iff.mpr (List.mem_flatten.mpr ⟨_,hc,hb⟩))
  obtain ⟨f,hf⟩ := (hh C hc).2
  refine ⟨_,List.mem_map.mpr ⟨e,he,rfl⟩,?_⟩
  intro c h'
  rw [←normalize hm,hf _ hb,←hf _ h']
  exact own _

theorem passes (hp : L.Perm A.flatten) (hs : Solid A) (ht : Filled [L] M R) :
    Filled A M R := by
  intro w
  rcases ht w with hr|⟨C,hc,ha⟩|hm
  · exact .inl hr
  · have hh := List.mem_singleton.mp hc
    subst C
    right; left
    apply Classical.byContradiction
    intro hn
    have hz (D) (hd : D∈A) : bit D w=0 ∧ total D (mark w)=0 := by
      exact ⟨Classical.byContradiction (fun h => hn ⟨D,hd,.inl h⟩),
        Classical.byContradiction (fun h => hn ⟨D,hd,.inr h⟩)⟩
    have hb := flatten_bit hs (w:=w) (fun D hd => (hz D hd).1)
    have hm : total A.flatten (mark w)=0 := by
      clear hn hb hs hp
      induction A with
      | nil => rfl
      | cons D A ih =>
        have := ih (fun E he => hz E (List.mem_cons_of_mem _ he))
        have hh := (hz D List.mem_cons_self).2
        simp [total] at this hh ⊢
        first | omega | simp [this,hh]
    rw [←sums_perm hp] at hm
    unfold bit at hb
    rw [←sums_perm hp] at hb
    exact ha.elim (fun ne => ne hb) (fun ne => ne hm)
  exact .inr (.inr hm)

theorem active_group (hp : L.Perm A.flatten) : Greylag.live L≤groups A := by
  by_cases hn : L=[]
  · simp [Greylag.live,hn]
  obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil _ hn
  obtain ⟨C,hc,he⟩ := List.mem_flatten.mp (hp.mem_iff.mp hb)
  have := live_mem hc (List.ne_nil_of_mem he)
  unfold Greylag.live; split <;> omega

end Ternary.Sparrowhawk
