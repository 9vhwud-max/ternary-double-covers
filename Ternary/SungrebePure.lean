import Ternary.SungrebeFour

/-! Selecting a surviving ordinary template or merging them all. -/
namespace Ternary.Sungrebe
open Lower Chart
set_option maxHeartbeats 2660000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Coot
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}
variable {x y : Nat} {e f : Sheet d}

theorem merger (a : Sheet (d+1)) :
    (∀ b, Matches a b → Matches (wide (d+1)) b) ∨
      ∃ r : Motion (d+1), Direct r ∧ admits none (r.tag a).1=1 := by
  have help (t : Option Side) (s : Side)
      (ha : match t with | none => isPair s=1 | some z => s=z)
      (h : admits none t≠1) : isPair s=1 := by
    cases t with
    | none => exact ha
    | some v =>
      have hs : s=v := ha
      subst s
      cases v with
      | one i => exact False.elim (h (star_one i))
      | omitOne i => rfl
  induction d with
  | zero =>
    by_cases hp : admits none a.1=1
    · exact .inr ⟨still _,fun _ _ g => g,hp⟩
    exact .inl (fun b hb => ⟨help a.1 b.1 hb.1 hp,trivial⟩)
  | succ d ih =>
    by_cases hp : admits none a.1=1
    · exact .inr ⟨still _,fun _ _ g => g,hp⟩
    rcases ih a.2 with h|⟨r,hr,ht⟩
    · exact .inl (fun b hb => ⟨help a.1 b.1 hb.1 hp,h _ hb.2⟩)
    refine .inr ⟨thenDo (behind r) (exchange d),?_,ht⟩
    intro e w hw
    have hh := hr e.2 (w.1,w.2.2) hw.2
    exact ⟨hh.1,hw.1,hh.2⟩

theorem reach (hd : Drawn V S) :
    (∃ r : Motion (d+1), Direct r ∧ 1≤(cutSheets none (S.map r.tag)).length) ∨
    Drawn V [wide (d+1)] := by
  by_cases hx : ∃ a∈S, ¬ ∀ b, Matches a b → Matches (wide (d+1)) b
  · obtain ⟨a,ha,hh⟩ := hx
    obtain ⟨r,hr,hp⟩ := (merger a).resolve_left hh
    exact .inl ⟨r,hr,keeps_one (List.mem_map.mpr ⟨a,ha,rfl⟩) hp⟩
  right
  intro C hc hn
  obtain ⟨a,ha,hm⟩ := hd C hc hn
  have he : ∀ b, Matches a b → Matches (wide (d+1)) b :=
    Classical.byContradiction (fun hh => hx ⟨a,ha,hh⟩)
  exact ⟨_,List.mem_cons_self,fun b hb => he b (hm b hb)⟩

end Ternary.Sungrebe
