import Ternary.TattlerStem

/-! Surplus one forces a single fixed prefix even with the colour exception. -/
namespace Ternary.Tattler
open Lower Chart
set_option maxHeartbeats 2610000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag
open DawnMix
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
open Bulbul Rosefinch

theorem tri_pure (g : crop none B=[]) (q : Three B) (c : Clean B)
    (s : ∀ v, Stem (crop (some v) B)) : Pure B := by
  intro b hb
  obtain ⟨i,e⟩ := Tattler.pair_first g b hb
  obtain ⟨v,p⟩ := good_letter b.1
  have k := stem_pure (s v) (all_letters q c v) _ (crop_mem hb (some v) p)
  rw [AllPair,e]
  exact k

theorem stem (h : Mixed L M) (c : Clean L) (k : L.length + M.length ≤ 2^d+1) :
    Stem L := by
  induction d with
  | zero => trivial
  | succ d ih =>
    by_cases a : L=[]
    · subst L;exact pure_stem (fun _ g => by contradiction)
    obtain ⟨lo,t,f⟩ := unit_step h c k a
    have s (v : Fin 3) := ih (mixed_at h v) (c.2 _) (lo v)
    by_cases q : Three L
    · exact .inl (tri_pure (t q) q c s)
    obtain ⟨v,g⟩ := flat_row (f q) a
    exact .inr ⟨f q,g ▸ s v⟩

theorem panel (h : Mixed L M) (c : Clean L) (k : L.length + M.length ≤ 2^d+1) :
    Panel L := stem_panel (stem h c k)

end Ternary.Tattler
