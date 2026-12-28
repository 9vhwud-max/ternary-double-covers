import Ternary.OilbirdGame

/-! The strict additive bound for arbitrary triples of templates. -/
namespace Ternary.Oilbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}


/-- No bound on the number of groups, their sizes or the arity of a head. -/
theorem three_templates {e f g : Sheet j} (h : DawnMix.Mixed A.flatten M)
    (he : Solid A) (hg : ∀ C∈A, (∀ b∈C, Matches e b) ∨
      (∀ b∈C, Matches f b) ∨ (∀ b∈C, Matches g b)) :
    2^j+groups A ≤ A.flatten.length+M.length := by
  have v : Cold (triple false e false f false g) A := by
    intro C hc _
    rcases hg C hc with hm|hm|hm
    · exact ⟨e,by simp [triple],hm⟩
    · exact ⟨f,by simp [triple],hm⟩
    exact ⟨g,by simp [triple],hm⟩
  have t := game j e f g false false (by simp) he v (by simp) (mixed_filled h he)
  simpa only [flatten_count,Greylag.size,List.length_nil,Nat.add_zero] using t

end Ternary.Oilbird
