import Ternary.JadeDiagTail

/-! The 3-cell test uses the full multiplicity vector on each tail.
The three cells need not be on a permutation diagonal. -/
namespace Ternary.JadeDiag
open Lower Chart DawnMix
set_option maxHeartbeats 2600000
variable {d : Nat} {A M : List (Box (d+2))} {R : List (Box d)}

noncomputable def profile (A M : List (Box (d+2))) (u : I → Cell) (t : Box d) :=
  fun i => amount A M t (u i)

noncomputable def price (A M : List (Box (d+2))) (R : List (Box d)) (u : I → Cell) :=
  total R (fun t => cost (profile A M u t))

noncomputable def load (A M : List (Box (d+2))) (R : List (Box d)) (v : Cell) :=
  total R (fun t => active (amount A M t v))

noncomputable def rebate (A M : List (Box (d+2))) (R : List (Box d)) (u : I → Cell) :=
  total R (fun t => repeats (amount A M t (u 0)) (amount A M t (u 1)) (amount A M t (u 2)))

theorem compressed (h : Mixed A M) (p : Represents A M R) (u : I → Cell) :
    Mixed (pack R id (profile A M u) 1) (pack R id (profile A M u) 2) ∧
    (pack R id (profile A M u) 1).length + (pack R id (profile A M u) 2).length =
      price A M R u := by
  exact ⟨reassemble R id (profile A M u) (fun t m i => small h p t m (u i))
    (fun i x => exactTotal h p (u i) x), packPrice _ _ _⟩

theorem anyThree (lo : Floor (d+1)) (h : Mixed A M) (p : Represents A M R) (u : I → Cell) :
    2^(d+1) ≤ price A M R u := by
  obtain ⟨g,e⟩ := compressed h p u
  rw [←e];exact lo _ _ g

theorem bill (h : Mixed A M) (p : Represents A M R) (u : I → Cell) :
    price A M R u + rebate A M R u = tri (fun i => load A M R (u i)) := by
  unfold price rebate tri load
  rw [←total_plus,←total_plus,←total_plus]
  have e (t : Box d) (m : t ∈ R) :=
    (costRule (profile A M u t) (fun i => small h p t m (u i))).1
  exact Nat.le_antisymm (total_le _ _ _ (fun t m => Nat.le_of_eq (e t m)))
    (total_le _ _ _ (fun t m => Nat.le_of_eq (e t m).symm))

theorem compatibility (lo : Floor (d+1)) (h : Mixed A M) (p : Represents A M R)
    (u : I → Cell) :
    2^(d+1) + rebate A M R u ≤ tri (fun i => load A M R (u i)) := by
  rw [←bill h p]
  exact Nat.add_le_add_right (anyThree lo h p u) _

/-- Summed over an arbitrary list of triples, with repetitions allowed. -/
theorem pool (lo : Floor (d+1)) (h : Mixed A M) (p : Represents A M R)
    (U : List (I → Cell)) :
    2^(d+1)*U.length + total U (rebate A M R) ≤
      total U (fun u => tri (fun i => load A M R (u i))) := by
  rw [←total_const,←total_plus]
  exact total_le _ _ _ (fun u _ => compatibility lo h p u)

def graph (f : I → I) (i : I) : Cell := (i,f i)

def pencil (a b c : I) (i : I) := if i=0 then a else if i=1 then b else c

theorem allMaps (lo : Floor (d+1)) (h : Mixed A M) (p : Represents A M R) :
    27*2^(d+1) + tri (fun a => tri (fun b => tri (fun c =>
      rebate A M R (graph (pencil a b c))))) ≤
    9 * grid (fun i j => load A M R (i,j)) := by
  have sum {f g : I → Nat} (k : ∀ i, f i ≤ g i) : tri f ≤ tri g :=
    Nat.add_le_add (Nat.add_le_add (k 0) (k 1)) (k 2)
  have k := sum fun a => sum fun b => sum fun c =>
    compatibility lo h p (graph (pencil a b c))
  have e (a b c : I) : tri (fun i => load A M R (graph (pencil a b c) i)) =
      load A M R (0,a) + load A M R (1,b) + load A M R (2,c) := by
    simp [tri,graph,pencil]
  simp only [e] at k
  simp only [grid,tri] at k ⊢
  omega

end Ternary.JadeDiag
