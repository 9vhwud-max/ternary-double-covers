import Ternary.LinnetTail

/-! Joint slack at the nine-dimensional parity-repair boundary. -/
namespace Ternary.Linnet
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Active

theorem nine_repair {L : List (Box 9)} (h : Double L)
    {i : Fin 9} {R : List (Box 8)} (hr : Repairs L i R) :
    535 ≤ L.length + R.length := by
  have := repair_bound (fun _ => lower8) (fun _ => Oak.lower8m) h hr
  omega

/-- The three ordinary sections and the repaired projection have at most
one unused unit between them when the combined length reaches 535. -/
theorem repair_edge {L : List (Box 9)} (h : Double L)
    {i : Fin 9} {R : List (Box 8)} (hr : Repairs L i R)
    (tight : L.length + R.length = 535) :
    let f := (oddSlice L i none).length + 2*R.length
    259 ≤ f ∧ f ≤ 260 ∧
    (∀ v : Fin 3, 270 ≤ (restrictList L i v).length ∧ (restrictList L i v).length ≤ 271) ∧
    (f=260 ↔ ∀ v : Fin 3, (restrictList L i v).length=270) := by
  have s := Oak.lower8m (repaired h hr)
  simp only [List.length_append] at s
  have e (v : Fin 3) : oddSlice L i (some v) = restrictList L i v := by
    simp only [oddSlice,restrictList,overlap]
    rfl
  have u := oddSlice_sizes L i
  simp only [Active.sum4,sum3,e] at u
  have k (v : Fin 3) := lower8 (restrict_double h i v)
  have := k 0; have := k 1; have := k 2
  dsimp only
  refine ⟨by omega,by omega,?_,?_⟩
  · intro v
    rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> omega
  · constructor
    · intro eq v
      rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> omega
    · intro e
      have := e 0; have := e 1; have := e 2; omega

theorem repair_necessary {L : List (Box 9)} (h : Double L) (v : L.length < 512)
    {i : Fin 9} {R : List (Box 8)} (hr : Repairs L i R) :
    24 ≤ R.length ∧ (L.length = 503 → 32 ≤ R.length) := by
  have := nine_repair h hr
  omega

theorem at_most_eight {d : Nat} {L : List (Box d)} (h : Double L)
    (mask : Word Bool d) (size : marked mask ≤ 8)
    (hd : 8 ≤ d) (off : ∀ i, axis mask i = false → inactive L i) :
    cascade 259 270 (d-8) ≤ L.length := by
  apply mixed_mask (fun _ => Oak.lower8m) (fun _ => lower8) h mask size hd
  intro c hc
  apply clean_count h
  intro i
  cases e : axis mask i with
  | false => exact .inl (off i e)
  | true => exact .inr (hc i e)

end Ternary.Linnet
