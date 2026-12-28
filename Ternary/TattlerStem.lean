import Ternary.TattlerRow

/-! A fixed prefix followed by an all-pair list, hence a panel. -/
namespace Ternary.Tattler
open Lower Chart
set_option maxHeartbeats 2610000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag
open DawnMix
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
open Bulbul Rosefinch

/-- A fixed prefix of arbitrary sides followed by an all-pair list. -/
def Stem : {d : Nat} → List (Box d) → Prop
  | 0, _ => True
  | _+1, B => Pure B ∨ flat B ∧ Stem (Row B)

theorem pure_stem (p : Pure L) : Stem L := by
  cases d with
  | zero => trivial
  | succ _ => exact .inl p

theorem stem_pure (s : Stem L) (f : Full L) : Pure L := by
  induction d with
  | zero => exact fun _ _ => trivial
  | succ d ih =>
    rcases s with p|⟨g,h⟩
    · exact p
    obtain ⟨b,hb,q⟩ := f
    obtain ⟨p,i,e⟩ := Greenshank.pure_tail q
    have t := ih h ⟨b.2,List.mem_map.mpr ⟨_,hb,rfl⟩,p⟩
    intro a ha
    have u := t a.2 (List.mem_map.mpr ⟨_,ha,rfl⟩)
    rw [AllPair,g a ha b hb,e]
    exact u

theorem stem_panel (s : Stem L) : Panel L := by
  induction d with
  | zero => intro i;exact Fin.elim0 i
  | succ d ih =>
    rcases s with p|⟨f,w⟩
    · exact pair_panel p
    intro i
    cases i using Fin.cases with
    | zero =>
      cases L with
      | nil => left;intro b h;contradiction
      | cons b B =>
        cases e : b.1 with
        | one v =>
          exact .inr ⟨v,fun c hc => (f c hc b List.mem_cons_self).trans e⟩
        | omitOne v =>
          left;intro c hc
          change zed c.1=0
          rw [f c hc b List.mem_cons_self,e]
          rfl
    | succ j =>
      rcases ih w j with u|⟨v,u⟩
      · left;exact fun b m => u b.2 (List.mem_map.mpr ⟨_,m,rfl⟩)
      · right;exact ⟨v,fun b m => u b.2 (List.mem_map.mpr ⟨_,m,rfl⟩)⟩

end Ternary.Tattler
